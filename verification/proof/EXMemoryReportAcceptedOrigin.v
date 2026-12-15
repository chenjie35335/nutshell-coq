From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportJointFlags MemoryQueueAcceptedRetainedWidth.
Module EXMemoryReportAcceptedOrigin.
Theorem accepted_labelled_payload q choices k p0 p1 older i0 previous i1 states tokens stores entry
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 states) :
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.history choices k states tokens stores entry ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)
 (ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists e,entry=Some e /\
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload
 (MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q)
 (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e).
Proof.
 move=> History Enabled.
 have [e [At Width]]:=EXMemoryReportJointFlags.EXMemoryReportJointFlags.accepted_has_joint_capture
 q choices k p0 p1 older i0 previous i1 states tokens stores entry before after History Enabled.
 exists e. split;first exact At.
 rewrite (MemoryQueueAcceptedRetainedWidth.MemoryQueueAcceptedRetainedWidth.accepted_retained_payload q choices p0 p1 older i0 previous i1 states before after Enabled) Width.
 unfold DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width.
 exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Print Assumptions accepted_labelled_payload.
End EXMemoryReportAcceptedOrigin.
