From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.
From NutFixed Require Import CSRPortALU CSRPortIntent CSRPortLocal CSRPortSilentHistory
 CSRPortPairs CSRPortSilent CSRPortWrites CSRPortAssertions CSRIdPredicates UpdatedStatic.
Import CSRPortALU.CSRPortALU CSRPortIntent.CSRPortIntent CSRPortLocal.CSRPortLocal
 CSRPortWrites.CSRPortWrites CSRPortSilent.CSRPortSilent CSRPortData.CSRPortData.
Module CSRPortRelaxed.

Definition previous (q:option Store.t) (f:Store.t -> option request) :=
 match q with None => None | Some s => f s end.
(* The two stores here are distinct evaluation results, two edges apart.
   The request slots are instruction forms and pre-ALU source operands. *)
(* A suppressed reference write is accepted for an idempotent DUT set/clear.
   The extra case checks a zero register/immediate operand and the CSR read
   at the issuing cycle. It places no condition on the resulting write bus. *)
Definition corresponds q v f wr :=
 previous q f = wr \/
 exists (prior:Store.t) req, q = Some prior /\ f prior = Some req /\
    silent (read prior v) req /\ wr = None.
Definition corresponding q p s :=
 control q p s /\
 corresponds q (76597%num) mscratch_issue (mscratch_reference s) /\
 corresponds q (76567%num) sscratch_issue (sscratch_reference s) /\
 corresponds q (76563%num) pmpcfg0_issue (pmpcfg0_reference s) /\
 corresponds q (76561%num) pmpcfg1_issue (pmpcfg1_reference s).
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | Some now => corresponding (CSRPortSilentHistory.CSRPortSilentHistory.values older) (CSRPortSilentHistory.CSRPortSilentHistory.values prev) (LoCircuit.LoCircuit.current_values now)
 | None => False
 end.
Definition source_protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol source_gates choices (0%num) [::lo_module_0] inputs.

Definition valid q := match q with None => True | Some s => facts s end.
Lemma effect q v f wr en bus out :
 valid q -> corresponds q v f wr ->
 (forall x, facts x -> option_map data (f x) = issue x en bus) ->
 option_map data wr = out ->
 compatible q v en bus out.
Proof.
 move=> Good [Same|[prior [req [Eq [Port [Silent NoneSelected]]]]]] Issue <-.
 - left. rewrite -Same. destruct q as [x|]; last reflexivity.
   exact (Logic.eq_sym (Issue x Good)).
 - subst q wr. right. exists prior. split; first reflexivity.
   split; last reflexivity.
   change (issue prior en bus = Some (read prior v)).
   rewrite -(Issue prior Good) Port. cbn [option_map].
   by rewrite (silent_data (Store.acc v prior) req Silent).
Qed.
Lemma project q p s :
 valid q -> facts s -> corresponding q p s -> CSRPortSilentHistory.CSRPortSilentHistory.matched q p s.
Proof.
 move=> Old [Operands [M [S [P0 P1]]]] [Reset [L0 [L1 [L2 L3]]]].
 split; first exact Reset.
 have [_ R0] := mscratch_projection s Operands M.
 have [_ R1] := sscratch_projection s Operands S.
 have [_ R2] := pmpcfg0_projection s Operands P0.
 have [_ R3] := pmpcfg1_projection s Operands P1.
 split; first exact (effect _ _ _ _ _ _ _ Old L0
   (fun x hx => proj1 (mscratch_projection x (proj1 hx) (proj1 (proj2 hx)))) R0).
 split; first exact (effect _ _ _ _ _ _ _ Old L1
   (fun x hx => proj1 (sscratch_projection x (proj1 hx) (proj1 (proj2 (proj2 hx))))) R1).
 split; first exact (effect _ _ _ _ _ _ _ Old L2
   (fun x hx => proj1 (pmpcfg0_projection x (proj1 hx) (proj1 (proj2 (proj2 (proj2 hx)))))) R2).
 exact (effect _ _ _ _ _ _ _ Old L3
   (fun x hx => proj1 (pmpcfg1_projection x (proj1 hx) (proj2 (proj2 (proj2 (proj2 hx)))))) R3).
Qed.

Lemma bridge older prev current :
 valid (CSRPortSilentHistory.CSRPortSilentHistory.values older) -> good current -> source_gates older prev current ->
 CSRPortSilentHistory.CSRPortSilentHistory.gates older prev current.
Proof.
 unfold good,source_gates,CSRPortSilentHistory.CSRPortSilentHistory.gates. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 exact (project _ _ _).
Qed.
Lemma good_values current : good current -> valid (CSRPortSilentHistory.CSRPortSilentHistory.values (Some current)).
Proof.
 unfold good,CSRPortSilentHistory.CSRPortSilentHistory.values. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
Qed.

Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortSilentHistory.CSRPortSilentHistory.values older) -> good prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples CSRPortSilentHistory.CSRPortSilentHistory.gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good := evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval.
 exact (conj (bridge _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> CSRPortSilentHistory.CSRPortSilentHistory.protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good := evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init.
 exact (conj (bridge None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Print Assumptions source_to_ports.



Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortSilentHistory.CSRPortSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_49_38.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_38_enable lo_assert_38_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10012%num)
    port_type_10012).
 - change (Some (Store.acc (10012%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_49_38_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortSilentHistory.CSRPortSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_67_20.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_20_enable lo_assert_20_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9976%num)
    port_type_9976).
 - change (Some (Store.acc (9976%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_67_20_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortSilentHistory.CSRPortSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_69_18.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_18_enable lo_assert_18_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9972%num)
    port_type_9972).
 - change (Some (Store.acc (9972%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H2.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_69_18_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortSilentHistory.CSRPortSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_70_17.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_17_enable lo_assert_17_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9970%num)
    port_type_9970).
 - change (Some (Store.acc (9970%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H3.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_70_17_operands.

End CSRPortRelaxed.
