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
From NutFixed Require Import TLBDAssertionBoundary.
Module TLBDExactScope.
(* Exact original predicate and enable; no additional reset/ISA restriction. *)
Theorem assertion0_iff {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states) :
 lo_assert_dtlb_tlbExec_assert_2_0 choices p1 states <->
 (LoFormalVerification.LoFormalVerification.expr_true choices p1 [::] (F.PropertyEnable 0)
   lo_module_0_ports lo_module_0_stmts lo_assert_0_enable (view_state view) ->
  IndividualDEdge.response_ok IndividualDEdge.Data (lane_store source)).
Proof.
 rewrite (TLBDAssertionBoundary.TLBDAssertionBoundary.check0_iff choices p1 states
  (view_state view) (view_root view)).
 split.
 - move=> Checked Enabled.
   exact (proj1 (TLBDObservedBoundary.TLBDObservedBoundary.observed_iff
    IndividualDEdge.Data source view) (Checked Enabled)).
 - move=> Supported Enabled.
   exact (proj2 (TLBDObservedBoundary.TLBDObservedBoundary.observed_iff
    IndividualDEdge.Data source view) (Supported Enabled)).
Qed.
(* Exact original predicate and enable; no additional reset/ISA restriction. *)
Theorem assertion1_iff {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states) :
 lo_assert_dtlb_tlbExec_assert_1_1 choices p1 states <->
 (LoFormalVerification.LoFormalVerification.expr_true choices p1 [::] (F.PropertyEnable 1)
   lo_module_0_ports lo_module_0_stmts lo_assert_1_enable (view_state view) ->
  IndividualDEdge.response_ok IndividualDEdge.Address (lane_store source)).
Proof.
 rewrite (TLBDAssertionBoundary.TLBDAssertionBoundary.check1_iff choices p1 states
  (view_state view) (view_root view)).
 split.
 - move=> Checked Enabled.
   exact (proj1 (TLBDObservedBoundary.TLBDObservedBoundary.observed_iff
    IndividualDEdge.Address source view) (Checked Enabled)).
 - move=> Supported Enabled.
   exact (proj2 (TLBDObservedBoundary.TLBDObservedBoundary.observed_iff
    IndividualDEdge.Address source view) (Supported Enabled)).
Qed.
(* Exact original predicate and enable; no additional reset/ISA restriction. *)
Theorem assertion2_iff {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states) :
 lo_assert_dtlb_tlbExec_assert_2 choices p1 states <->
 (LoFormalVerification.LoFormalVerification.expr_true choices p1 [::] (F.PropertyEnable 2)
   lo_module_0_ports lo_module_0_stmts lo_assert_2_enable (view_state view) ->
  IndividualDEdge.response_ok IndividualDEdge.Valid (lane_store source)).
Proof.
 rewrite (TLBDAssertionBoundary.TLBDAssertionBoundary.check2_iff choices p1 states
  (view_state view) (view_root view)).
 split.
 - move=> Checked Enabled.
   exact (proj1 (TLBDObservedBoundary.TLBDObservedBoundary.observed_iff
    IndividualDEdge.Valid source view) (Checked Enabled)).
 - move=> Supported Enabled.
   exact (proj2 (TLBDObservedBoundary.TLBDObservedBoundary.observed_iff
    IndividualDEdge.Valid source view) (Supported Enabled)).
Qed.
End TLBDExactScope.
Print Assumptions TLBDExactScope.assertion0_iff.
Print Assumptions TLBDExactScope.assertion1_iff.
Print Assumptions TLBDExactScope.assertion2_iff.
