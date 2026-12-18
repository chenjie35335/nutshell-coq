From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortGuardEdges CSRPortGuardSources CSRPortReserved.
From NutFixed Require Import CSRPortGuardPolicy.
From NutFixed Require Import CSRPortGuardIntent.
Module CSRPortGuardRelaxed.
Import CSRPortALU.CSRPortALU CSRPortGuardIntent.Instructions CSRPortGuardLocal CSRPortSilent.CSRPortSilent CSRPortTrapLogic.CSRPortTrapLogic CSRPortData.CSRPortData.
Import CSRPortGuardPolicy.CSRPortGuardPolicy.
Import CSRIdPredicates.CSRIdPredicates.
Lemma port_type_10002 : abstract_node_types (10002%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_10010 : abstract_node_types (10010%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9994 : abstract_node_types (9994%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9996 : abstract_node_types (9996%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.


Definition corresponding q p s :=
 control q p s /\
 corresponds q (76583%num) EPC (Store.acc (20529%num) s) mepc_issue (mepc_reference s) /\
 corresponds q (76595%num) VEC (Store.acc (19340%num) s) mtvec_issue (mtvec_reference s) /\
 corresponds q (76589%num) IRQ (Store.acc (21020%num) s) mideleg_issue (mideleg_reference s) /\
 corresponds q (76591%num) EXC (Store.acc (21023%num) s) medeleg_issue (medeleg_reference s).
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | Some now => corresponding (CSRPortGuardSilentHistory.values older) (CSRPortGuardSilentHistory.values prev) (LoCircuit.LoCircuit.current_values now)
 | None => False
 end.
Definition source_protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol source_gates choices (0%num) [::lo_module_0] inputs.

Local Notation valid := (CSRPortGuardPolicy.CSRPortGuardPolicy.valid facts).
Lemma project q p s :
 valid q -> facts s -> corresponding q p s -> CSRPortGuardSilentHistory.matched q p s.
Proof.
 move=> Old [Operands [M [S [P0 P1]]]] [Reset [L0 [L1 [L2 L3]]]].
 split; first exact Reset.
 have [_ R0] := mepc_projection s Operands M.
 have [_ R1] := mtvec_projection s Operands S.
 have [_ R2] := mideleg_projection s Operands P0.
 have [_ R3] := medeleg_projection s Operands P1.
 split; first exact (effect facts _ _ _ _ _ _ _ _ _ Old L0
   (fun x hx => proj1 (mepc_projection x (proj1 hx) (proj1 (proj2 hx)))) R0).
 split; first exact (effect facts _ _ _ _ _ _ _ _ _ Old L1
   (fun x hx => proj1 (mtvec_projection x (proj1 hx) (proj1 (proj2 (proj2 hx))))) R1).
 split; first exact (effect facts _ _ _ _ _ _ _ _ _ Old L2
   (fun x hx => proj1 (mideleg_projection x (proj1 hx) (proj1 (proj2 (proj2 (proj2 hx)))))) R2).
 exact (effect facts _ _ _ _ _ _ _ _ _ Old L3
   (fun x hx => proj1 (medeleg_projection x (proj1 hx) (proj2 (proj2 (proj2 (proj2 hx)))))) R3).
Qed.

Lemma bridge older prev current :
 valid (CSRPortGuardSilentHistory.values older) -> good current -> source_gates older prev current ->
 CSRPortGuardSilentHistory.gates older prev current.
Proof.
 unfold good,source_gates,CSRPortGuardSilentHistory.gates. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 exact (project _ _ _).
Qed.
Lemma good_values current : good current -> valid (CSRPortGuardSilentHistory.values (Some current)).
Proof.
 unfold good,CSRPortGuardSilentHistory.values. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
Qed.

Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortGuardSilentHistory.values older) -> good prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples CSRPortGuardSilentHistory.gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good := evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval.
 exact (conj (bridge _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> CSRPortGuardSilentHistory.protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good := evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init.
 exact (conj (bridge None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Print Assumptions source_to_ports.



Theorem lo_assert_backend_wbu_checker_checker_assert_54_33_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortGuardSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_54_33.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_33_enable lo_assert_33_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10002%num)
    port_type_10002).
 - change (Some (Store.acc (10002%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_54_33_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_50_37_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortGuardSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_50_37.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_37_enable lo_assert_37_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10010%num)
    port_type_10010).
 - change (Some (Store.acc (10010%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_50_37_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_58_29_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_58_29 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortGuardSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_58_29.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 29 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_29_enable lo_assert_29_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9994%num)
    port_type_9994).
 - change (Some (Store.acc (9994%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H2.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_58_29_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_57_30_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortGuardSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_57_30.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_30_enable lo_assert_30_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9996%num)
    port_type_9996).
 - change (Some (Store.acc (9996%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H3.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_57_30_operands.

End CSRPortGuardRelaxed.
