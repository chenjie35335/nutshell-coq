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
From NutFixed Require Import TLBExecution TLBRegisters TLBBindings TLBCanonical TLBReadMuxIGeneral.
From NutTLBProtocol Require Import ProtocolIRead.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane ProtocolIRegs.
Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.

From NutFixed Require Import TLBIIndividualProof TLBIMinimalCapture TLBRegisterWidths.
From NutFixed Require Import TLBIObservedBoundary.
Module TLBIAssertionBoundary.
Theorem check3_iff choices phase states state :
 C.state_at [::] states = Some state ->
 (lo_assert_itlb_tlbExec_assert_2_3 choices phase states <->
  (LoFormalVerification.LoFormalVerification.expr_true choices phase [::] (F.PropertyEnable 3)
 lo_module_0_ports lo_module_0_stmts lo_assert_3_enable state -> IndividualIObservation.safe IndividualIEdge.Data (C.current_values state))).
Proof.
 move=> Root. split.
 - move=> Assertion Enabled.
   unfold lo_assert_itlb_tlbExec_assert_2_3 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 3 choices phase lo_assert_3_enable lo_assert_3_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local.
   have [_ Value] := Local Enabled.
   right.
   change (Some (Store.acc (5927%num) (C.current_values state)) = Some [::true]) in Value.
   exact (Some_inj Value).
 - move=> Supported.
   unfold lo_assert_itlb_tlbExec_assert_2_3.
   apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 3 choices phase lo_assert_3_enable lo_assert_3_predicate states
 nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> Enabled.
   have Assertion := IndividualIAssertions.check3 choices phase states state Root (Supported Enabled).
   unfold lo_assert_itlb_tlbExec_assert_2_3 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 3 choices phase lo_assert_3_enable lo_assert_3_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local. exact (Local Enabled).
Qed.
Theorem check4_iff choices phase states state :
 C.state_at [::] states = Some state ->
 (lo_assert_itlb_tlbExec_assert_1_4 choices phase states <->
  (LoFormalVerification.LoFormalVerification.expr_true choices phase [::] (F.PropertyEnable 4)
 lo_module_0_ports lo_module_0_stmts lo_assert_4_enable state -> IndividualIObservation.safe IndividualIEdge.Address (C.current_values state))).
Proof.
 move=> Root. split.
 - move=> Assertion Enabled.
   unfold lo_assert_itlb_tlbExec_assert_1_4 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 4 choices phase lo_assert_4_enable lo_assert_4_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local.
   have [_ Value] := Local Enabled.
   right.
   change (Some (Store.acc (5930%num) (C.current_values state)) = Some [::true]) in Value.
   exact (Some_inj Value).
 - move=> Supported.
   unfold lo_assert_itlb_tlbExec_assert_1_4.
   apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 4 choices phase lo_assert_4_enable lo_assert_4_predicate states
 nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> Enabled.
   have Assertion := IndividualIAssertions.check4 choices phase states state Root (Supported Enabled).
   unfold lo_assert_itlb_tlbExec_assert_1_4 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 4 choices phase lo_assert_4_enable lo_assert_4_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local. exact (Local Enabled).
Qed.
Theorem check5_iff choices phase states state :
 C.state_at [::] states = Some state ->
 (lo_assert_itlb_tlbExec_assert_5 choices phase states <->
  (LoFormalVerification.LoFormalVerification.expr_true choices phase [::] (F.PropertyEnable 5)
 lo_module_0_ports lo_module_0_stmts lo_assert_5_enable state -> IndividualIObservation.safe IndividualIEdge.Valid (C.current_values state))).
Proof.
 move=> Root. split.
 - move=> Assertion Enabled.
   unfold lo_assert_itlb_tlbExec_assert_5 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 5 choices phase lo_assert_5_enable lo_assert_5_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local.
   have [_ Value] := Local Enabled.
   right.
   change (Some (Store.acc (5932%num) (C.current_values state)) = Some [::true]) in Value.
   exact (Some_inj Value).
 - move=> Supported.
   unfold lo_assert_itlb_tlbExec_assert_5.
   apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 5 choices phase lo_assert_5_enable lo_assert_5_predicate states
 nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> Enabled.
   have Assertion := IndividualIAssertions.check5 choices phase states state Root (Supported Enabled).
   unfold lo_assert_itlb_tlbExec_assert_5 in Assertion.
   have Local := (proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 5 choices phase lo_assert_5_enable lo_assert_5_predicate states
 nutcore_top_lookup nutcore_instance_free)) Assertion.
   rewrite Root in Local. exact (Local Enabled).
Qed.
End TLBIAssertionBoundary.
Print Assumptions TLBIAssertionBoundary.check3_iff.
Print Assumptions TLBIAssertionBoundary.check4_iff.
Print Assumptions TLBIAssertionBoundary.check5_iff.
