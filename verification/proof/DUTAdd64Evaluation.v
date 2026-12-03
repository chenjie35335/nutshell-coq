From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys LoEvalInputs
 DUTAdd64Cone DUTAdd64Membership OriginalALUAssertion.
Module ADC := LoCircuit.LoCircuit.
Module ADR := LoFormalCircuit.LoFormalCircuit.
Module ADS := LoFormalSnapshots.LoFormalSnapshots.
Strategy -100 [nut_initial_known nut_pending].
Lemma add64_member_node statement :
 List.In statement dut_add64_cone_stmts -> exists sink body,
 statement = @Snode VarOrder.T sink body.
Proof.
 cbn [dut_add64_cone_stmts].
 intros [E|[E|[E|[E|[E|[E|[E|[E|Empty]]]]]]]];
 try contradiction; subst statement; do 2 eexists; reflexivity.
Qed.
Local Opaque lo_module_0_stmts ADC.pending ADC.reg_ids.
Theorem add64_evaluation_equations choices phase previous sample resetting states :
 ADR.eval_module choices phase 1 [::lo_module_0] (N.of_nat 0) [::]
 previous sample resetting = Some states ->
 exists state types, ADC.state_at [::] states = Some state /\
 dut_add64_driver_equations choices phase [::] types (ADC.current_values state).
Proof.
 move=> Run.
 have Valid : ADC.valid_sample lo_module_0_ports sample = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _
 nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have [state [types [Root Equations]]] :=
 ADS.eval_module_node_equations choices phase 1 [::lo_module_0] (N.of_nat 0)
 [::] previous sample resetting states lo_module_0_ports lo_module_0_stmts
 nutcore_top_lookup Run nut_pending_targets_nodup Disjoint.
 exists state,types. split; first exact Root.
 unfold dut_add64_driver_equations. apply List.Forall_forall.
 move=> statement Member.
 have [sink [body Equal]] := add64_member_node statement Member.
 subst statement. change (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation
 choices phase [::] types (ADC.current_values state) sink body).
 apply Equations. apply snode_is_pending. exact (add64_member_actual _ Member).
Qed.
Print Assumptions add64_evaluation_equations.
