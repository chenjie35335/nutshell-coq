From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryQueueReportedAddress DUTMemoryReportAddressRoute MemoryQueueAcceptedReportConditions MemoryQueueAcceptedReportedWidth.
Module MemoryQueueAcceptedRetainedAddress.




Theorem accepted_retained_payload q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload(NutProof.DUTMemoryQueueReportedAddress.DUTMemoryQueueReportedAddress.address_field q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format(Store.acc 9%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Enabled.
 have Input:=MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.enqueue_needs_input q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 have[Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 rewrite(NutProof.DUTMemoryQueueReportedAddress.DUTMemoryQueueReportedAddress.reported_payload q after Input).
 have Address:Store.acc(NutProof.DUTMemoryQueueReportedAddress.DUTMemoryQueueReportedAddress.report_address q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format(Store.acc 9%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
 { destruct q.
   - exact(DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.active_load_address after Response Flags).
   - exact(DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.active_store_address after Response(proj1 Flags)(proj2 Flags)). }
 rewrite Address. unfold DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Print Assumptions accepted_retained_payload.
End MemoryQueueAcceptedRetainedAddress.
