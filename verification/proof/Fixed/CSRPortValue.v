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
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortValueCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import CSRPortValuePorts CSRPortValueTrace CSRPortValueMasks CSRPortValuePolicy CSRPortValueIntent.
Module CSRPortValueRelaxed.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow
 CSRPortValueHistory CSRPortValuePolicy CSRPortValueLocal CSRPortValueInstructions CSRIdPredicates.CSRIdPredicates.
Lemma port_type_9984 : abstract_node_types (9984%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9998 : abstract_node_types (9998%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Definition corresponding q p s :=
 (control q p s /\ (selected s -> cold p = false)) /\
 corresponds q (76569%num) stval_issue (stval_reference s) /\
 corresponds q (76579%num) mtval_issue (mtval_reference s).
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | Some now => corresponding (CSRPortValueTrace.values older) (CSRPortValueTrace.values prev) (LoCircuit.LoCircuit.current_values now)
 | None => False
 end.
Definition source_protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol source_gates choices (0%num) [::lo_module_0] inputs.

Local Notation valid := (CSRPortValuePolicy.valid facts).
Lemma project q p s :
 valid q -> facts s -> corresponding q p s -> CSRPortValueTrace.matched q p s.
Proof.
 move=> Old [Operands [M S]] [Reset [L0 L1]].
 split; first exact Reset.
 have [_ R0] := stval_projection s Operands M.
 have [_ R1] := mtval_projection s Operands S.
 split; move=> _.
 - exact (effect facts _ _ _ _ _ _ Old L0
   (fun x hx => proj1 (stval_projection x (proj1 hx) (proj1 (proj2 hx)))) R0).
 - exact (effect facts _ _ _ _ _ _ Old L1
   (fun x hx => proj1 (mtval_projection x (proj1 hx) (proj2 (proj2 hx)))) R1).
Qed.

Lemma bridge older prev current :
 valid (CSRPortValueTrace.values older) -> good current -> source_gates older prev current ->
 CSRPortValueTrace.gates older prev current.
Proof.
 unfold good,source_gates,CSRPortValueTrace.gates. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 exact (project _ _ _).
Qed.
Lemma good_values current : good current -> valid (CSRPortValueTrace.values (Some current)).
Proof.
 unfold good,CSRPortValueTrace.values. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
Qed.

Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortValueTrace.values older) -> good prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples CSRPortValueTrace.gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good := evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval.
 exact (conj (bridge _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> CSRPortValueTrace.protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good := evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init.
 exact (conj (bridge None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Print Assumptions source_to_ports.



Theorem lo_assert_backend_wbu_checker_checker_assert_63_24_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_63_24 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortValueTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_63_24.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 24 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_24_enable lo_assert_24_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. left. exact Enabled. }
 have [H0 H1] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9984%num)
    port_type_9984).
 - change (Some (Store.acc (9984%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_63_24_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_56_31_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_56_31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortValueTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_56_31.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_31_enable lo_assert_31_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. right. exact Enabled. }
 have [H0 H1] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9998%num)
    port_type_9998).
 - change (Some (Store.acc (9998%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_56_31_operands.

End CSRPortValueRelaxed.
