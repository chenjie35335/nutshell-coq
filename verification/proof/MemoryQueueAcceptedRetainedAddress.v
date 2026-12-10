From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryQueueReportedAddress DUTMemoryReportAddressRoute MemoryQueueAcceptedReportConditions MemoryQueueAcceptedReportedWidth.
Module MemoryQueueAcceptedRetainedAddress.
Module A:=DUTMemoryQueueReportedAddress.DUTMemoryQueueReportedAddress.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Theorem accepted_retained_payload q choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc(Q.enq_fire_wire q)(L.lane_store after))=false ->
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload(A.address_field q)(L.lane_store after)=DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format(Store.acc 9%num(L.lane_store after)).
Proof.
 move=>Enabled.
 have Input:=MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.enqueue_needs_input q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 have[Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 rewrite(A.reported_payload q after Input).
 have Address:Store.acc(A.report_address q)(L.lane_store after)=DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format(Store.acc 9%num(L.lane_store after)).
 { destruct q.
   - exact(DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.active_load_address after Response Flags).
   - exact(DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.active_store_address after Response(proj1 Flags)(proj2 Flags)). }
 rewrite Address. unfold DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Print Assumptions accepted_retained_payload.
End MemoryQueueAcceptedRetainedAddress.
