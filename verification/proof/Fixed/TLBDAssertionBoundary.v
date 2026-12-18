From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution TLBRegisters TLBBindings TLBCanonical TLBReadMuxGeneral.
From NutTLBProtocol Require Import ProtocolDRead.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane ProtocolDRegs.
Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.

From NutFixed Require Import TLBDIndividualProof TLBDMinimalCapture TLBRegisterWidths.
From NutFixed Require Import TLBDObservedBoundary.
Module TLBDAssertionBoundary.
Theorem check0_iff choices phase states state :
 C.state_at [::] states = Some state ->
 (lo_assert_dtlb_tlbExec_assert_2_0 choices phase states <->
  (LoFormalVerification.LoFormalVerification.expr_true choices phase [::] (F.PropertyEnable 0)
 lo_module_0_ports lo_module_0_stmts lo_assert_0_enable state -> IndividualDObservation.safe IndividualDEdge.Data (C.current_values state))).
Proof.
 move=> Root. split.
 - move=> Assertion Enabled.
   unfold lo_assert_dtlb_tlbExec_assert_2_0 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 0 choices phase lo_assert_0_enable lo_assert_0_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local.
   have [_ Value] := Local Enabled.
   right.
   change (Some (Store.acc (4225%num) (C.current_values state)) = Some [::true]) in Value.
   exact (Some_inj Value).
 - move=> Supported.
   unfold lo_assert_dtlb_tlbExec_assert_2_0.
   apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 0 choices phase lo_assert_0_enable lo_assert_0_predicate states
 nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> Enabled.
   have Assertion := IndividualDAssertions.check0 choices phase states state Root (Supported Enabled).
   unfold lo_assert_dtlb_tlbExec_assert_2_0 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 0 choices phase lo_assert_0_enable lo_assert_0_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local. exact (Local Enabled).
Qed.
Theorem check1_iff choices phase states state :
 C.state_at [::] states = Some state ->
 (lo_assert_dtlb_tlbExec_assert_1_1 choices phase states <->
  (LoFormalVerification.LoFormalVerification.expr_true choices phase [::] (F.PropertyEnable 1)
 lo_module_0_ports lo_module_0_stmts lo_assert_1_enable state -> IndividualDObservation.safe IndividualDEdge.Address (C.current_values state))).
Proof.
 move=> Root. split.
 - move=> Assertion Enabled.
   unfold lo_assert_dtlb_tlbExec_assert_1_1 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 1 choices phase lo_assert_1_enable lo_assert_1_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local.
   have [_ Value] := Local Enabled.
   right.
   change (Some (Store.acc (4228%num) (C.current_values state)) = Some [::true]) in Value.
   exact (Some_inj Value).
 - move=> Supported.
   unfold lo_assert_dtlb_tlbExec_assert_1_1.
   apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 1 choices phase lo_assert_1_enable lo_assert_1_predicate states
 nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> Enabled.
   have Assertion := IndividualDAssertions.check1 choices phase states state Root (Supported Enabled).
   unfold lo_assert_dtlb_tlbExec_assert_1_1 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 1 choices phase lo_assert_1_enable lo_assert_1_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local. exact (Local Enabled).
Qed.
Theorem check2_iff choices phase states state :
 C.state_at [::] states = Some state ->
 (lo_assert_dtlb_tlbExec_assert_2 choices phase states <->
  (LoFormalVerification.LoFormalVerification.expr_true choices phase [::] (F.PropertyEnable 2)
 lo_module_0_ports lo_module_0_stmts lo_assert_2_enable state -> IndividualDObservation.safe IndividualDEdge.Valid (C.current_values state))).
Proof.
 move=> Root. split.
 - move=> Assertion Enabled.
   unfold lo_assert_dtlb_tlbExec_assert_2 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 2 choices phase lo_assert_2_enable lo_assert_2_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local.
   have [_ Value] := Local Enabled.
   right.
   change (Some (Store.acc (4230%num) (C.current_values state)) = Some [::true]) in Value.
   exact (Some_inj Value).
 - move=> Supported.
   unfold lo_assert_dtlb_tlbExec_assert_2.
   apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 2 choices phase lo_assert_2_enable lo_assert_2_predicate states
 nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> Enabled.
   have Assertion := IndividualDAssertions.check2 choices phase states state Root (Supported Enabled).
   unfold lo_assert_dtlb_tlbExec_assert_2 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 2 choices phase lo_assert_2_enable lo_assert_2_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local. exact (Local Enabled).
Qed.
End TLBDAssertionBoundary.
Print Assumptions TLBDAssertionBoundary.check0_iff.
Print Assumptions TLBDAssertionBoundary.check1_iff.
Print Assumptions TLBDAssertionBoundary.check2_iff.
