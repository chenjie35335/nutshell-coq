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
From NutFixed Require Import CSRPortIRQCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortIRQPorts CSRPortIRQTrace CSRPortIRQMasks CSRPortIRQPolicy CSRPortIRQIntent.
Module CSRPortIRQRelaxed.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow
 CSRPortIRQHistory CSRPortIRQPolicy CSRPortIRQLocal CSRPortIRQInstructions CSRIdPredicates.CSRIdPredicates.
Lemma port_type_9974 : abstract_node_types (9974%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_10024 : abstract_node_types (10024%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9980 : abstract_node_types (9980%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9978 : abstract_node_types (9978%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_10004 : abstract_node_types (10004%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_10006 : abstract_node_types (10006%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Definition corresponding q p s :=
 (control q p s /\ (selected s -> cold p = false)) /\
 corresponds q (76565%num) satp_issue (satp_reference s) /\
 corresponds q (76609%num) misa_issue (misa_reference s) /\
 corresponds q (76585%num) sie_issue (sie_reference s) /\
 corresponds q (76587%num) sip_issue (sip_reference s).
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | Some now => corresponding (CSRPortIRQTrace.values older) (CSRPortIRQTrace.values prev) (LoCircuit.LoCircuit.current_values now)
 | None => False
 end.
Definition source_protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol source_gates choices (0%num) [::lo_module_0] inputs.

Local Notation valid := (CSRPortIRQPolicy.valid facts).
Lemma project q p s :
 valid q -> facts s -> corresponding q p s -> CSRPortIRQTrace.matched q p s.
Proof.
 move=> Old [Operands [M [S [P0 P1]]]] [Reset [L0 [L1 [L2 L3]]]].
 split; first exact Reset.
 have [_ R0] := satp_projection s Operands M.
 have [_ R1] := misa_projection s Operands S.
 have [_ R2] := sie_projection s Operands P0.
 have [_ R3] := sip_projection s Operands P1.
 split; first exact (effect facts _ _ _ _ _ _ _ Old L0
   (fun x hx => proj1 (satp_projection x (proj1 hx) (proj1 (proj2 hx)))) R0).
 split; first exact (effect facts _ _ _ _ _ _ _ Old L1
   (fun x hx => proj1 (misa_projection x (proj1 hx) (proj1 (proj2 (proj2 hx))))) R1).
 split; first exact (effect facts _ _ _ _ _ _ _ Old L2
   (fun x hx => proj1 (sie_projection x (proj1 hx) (proj1 (proj2 (proj2 (proj2 hx)))))) R2).
 exact (effect facts _ _ _ _ _ _ _ Old L3
   (fun x hx => proj1 (sip_projection x (proj1 hx) (proj2 (proj2 (proj2 (proj2 hx)))))) R3).
Qed.

Lemma bridge older prev current :
 valid (CSRPortIRQTrace.values older) -> good current -> source_gates older prev current ->
 CSRPortIRQTrace.gates older prev current.
Proof.
 unfold good,source_gates,CSRPortIRQTrace.gates. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 exact (project _ _ _).
Qed.
Lemma good_values current : good current -> valid (CSRPortIRQTrace.values (Some current)).
Proof.
 unfold good,CSRPortIRQTrace.values. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
Qed.

Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortIRQTrace.values older) -> good prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples CSRPortIRQTrace.gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good := evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval.
 exact (conj (bridge _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> CSRPortIRQTrace.protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good := evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init.
 exact (conj (bridge None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Print Assumptions source_to_ports.



Theorem lo_assert_backend_wbu_checker_checker_assert_68_19_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_68_19 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortIRQTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_68_19.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 19 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_19_enable lo_assert_19_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. left. exact Enabled. }
 have [H0 [H1 [[H2 H4] [H3 H5]]]] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9974%num)
    port_type_9974).
 - change (Some (Store.acc (9974%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_68_19_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_43_44_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_43_44 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortIRQTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_43_44.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 44 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_44_enable lo_assert_44_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. right. left. exact Enabled. }
 have [H0 [H1 [[H2 H4] [H3 H5]]]] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10024%num)
    port_type_10024).
 - change (Some (Store.acc (10024%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_43_44_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_65_22_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_65_22 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortIRQTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_65_22.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 22 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_22_enable lo_assert_22_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. right. right. left. exact Enabled. }
 have [H0 [H1 [[H2 H4] [H3 H5]]]] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9980%num)
    port_type_9980).
 - change (Some (Store.acc (9980%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H2.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_65_22_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_66_21_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_66_21 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortIRQTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_66_21.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 21 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_21_enable lo_assert_21_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. right. right. right. left. exact Enabled. }
 have [H0 [H1 [[H2 H4] [H3 H5]]]] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9978%num)
    port_type_9978).
 - change (Some (Store.acc (9978%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H3.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_66_21_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_53_34_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_53_34 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortIRQTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_53_34.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 34 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_34_enable lo_assert_34_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. right. right. right. right. left. exact Enabled. }
 have [H0 [H1 [[H2 H4] [H3 H5]]]] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10004%num)
    port_type_10004).
 - change (Some (Store.acc (10004%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H4.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_53_34_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_52_35_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_52_35 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ Checks]]]] :=
    CSRPortIRQTrace.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_52_35.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 35 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_35_enable lo_assert_35_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> Enabled.
 have Valid : selected (LoCircuit.LoCircuit.current_values state).
 { exists choices, (LoFormalCircuit.LoFormalCircuit.observation_phase inputs), state.
   split; first reflexivity. right. right. right. right. right. exact Enabled. }
 have [H0 [H1 [[H2 H4] [H3 H5]]]] := Checks Valid.
 unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10006%num)
    port_type_10006).
 - change (Some (Store.acc (10006%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H5.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_52_35_operands.

End CSRPortIRQRelaxed.
