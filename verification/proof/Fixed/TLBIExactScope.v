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
From NutFixed Require Import TLBIAssertionBoundary.
Module TLBIExactScope.
(* Exact original predicate and enable; no additional reset/ISA restriction. *)
Theorem assertion3_iff {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states) :
 lo_assert_itlb_tlbExec_assert_2_3 choices p1 states <->
 (LoFormalVerification.LoFormalVerification.expr_true choices p1 [::] (F.PropertyEnable 3)
   lo_module_0_ports lo_module_0_stmts lo_assert_3_enable (view_state view) ->
  IndividualIEdge.response_ok IndividualIEdge.Data (lane_store source)).
Proof.
 rewrite (TLBIAssertionBoundary.TLBIAssertionBoundary.check3_iff choices p1 states
  (view_state view) (view_root view)).
 split.
 - move=> Checked Enabled.
   exact (proj1 (TLBIObservedBoundary.TLBIObservedBoundary.observed_iff
    IndividualIEdge.Data source view) (Checked Enabled)).
 - move=> Supported Enabled.
   exact (proj2 (TLBIObservedBoundary.TLBIObservedBoundary.observed_iff
    IndividualIEdge.Data source view) (Supported Enabled)).
Qed.
(* Exact original predicate and enable; no additional reset/ISA restriction. *)
Theorem assertion4_iff {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states) :
 lo_assert_itlb_tlbExec_assert_1_4 choices p1 states <->
 (LoFormalVerification.LoFormalVerification.expr_true choices p1 [::] (F.PropertyEnable 4)
   lo_module_0_ports lo_module_0_stmts lo_assert_4_enable (view_state view) ->
  IndividualIEdge.response_ok IndividualIEdge.Address (lane_store source)).
Proof.
 rewrite (TLBIAssertionBoundary.TLBIAssertionBoundary.check4_iff choices p1 states
  (view_state view) (view_root view)).
 split.
 - move=> Checked Enabled.
   exact (proj1 (TLBIObservedBoundary.TLBIObservedBoundary.observed_iff
    IndividualIEdge.Address source view) (Checked Enabled)).
 - move=> Supported Enabled.
   exact (proj2 (TLBIObservedBoundary.TLBIObservedBoundary.observed_iff
    IndividualIEdge.Address source view) (Supported Enabled)).
Qed.
(* Exact original predicate and enable; no additional reset/ISA restriction. *)
Theorem assertion5_iff {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states) :
 lo_assert_itlb_tlbExec_assert_5 choices p1 states <->
 (LoFormalVerification.LoFormalVerification.expr_true choices p1 [::] (F.PropertyEnable 5)
   lo_module_0_ports lo_module_0_stmts lo_assert_5_enable (view_state view) ->
  IndividualIEdge.response_ok IndividualIEdge.Valid (lane_store source)).
Proof.
 rewrite (TLBIAssertionBoundary.TLBIAssertionBoundary.check5_iff choices p1 states
  (view_state view) (view_root view)).
 split.
 - move=> Checked Enabled.
   exact (proj1 (TLBIObservedBoundary.TLBIObservedBoundary.observed_iff
    IndividualIEdge.Valid source view) (Checked Enabled)).
 - move=> Supported Enabled.
   exact (proj2 (TLBIObservedBoundary.TLBIObservedBoundary.observed_iff
    IndividualIEdge.Valid source view) (Supported Enabled)).
Qed.
End TLBIExactScope.
Print Assumptions TLBIExactScope.assertion3_iff.
Print Assumptions TLBIExactScope.assertion4_iff.
Print Assumptions TLBIExactScope.assertion5_iff.
