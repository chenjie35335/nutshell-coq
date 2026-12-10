From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryQueueReportedData DUTMemoryReportDataRoute MemoryQueueAcceptedReportConditions MemoryQueueAcceptedReportedWidth.
Module MemoryQueueAcceptedRetainedData.
Theorem accepted_retained_payload choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreData(ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7%num(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=> Enabled.
 have Input:=MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.enqueue_needs_input MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 have[Response[NotRead Write]]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 rewrite(DUTMemoryQueueReportedData.DUTMemoryQueueReportedData.store_reported_payload after Input).
 rewrite(DUTMemoryReportDataRoute.DUTMemoryReportDataRoute.active_report_data after Response NotRead Write).
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Print Assumptions accepted_retained_payload.
End MemoryQueueAcceptedRetainedData.
