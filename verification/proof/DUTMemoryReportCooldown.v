From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryBackendCooldown DUTLSUResponseRoute MemoryQueueAcceptedReportConditions.
Module DUTMemoryReportCooldown.
Lemma response_same_backend {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 rewrite DUTLSUResponseRoute.DUTLSUResponseRoute.report_fire_is_inner_response.
 exact(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view).
Qed.
Lemma response_zero_no_enqueue q choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true ->
 is_zero(Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true.
Proof.
 move=> Zero.
 case Enabled:(is_zero(Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v1)));first reflexivity.
 have [Active _]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 v0 v1 Enabled.
 rewrite Zero in Active. discriminate Active.
Qed.
Theorem accepted_cooldown q q' choices pp p0 p1 p2 p3 older ip sp i0 s0 i1 s1 i2 s2 i3 s3
 (vp:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pp older ip sp)
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 sp i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p3 s2 i3 s3) :
 is_zero(Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q')(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true /\
 is_zero(Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q')(ActualRegisterLane.ActualRegisterLane.lane_store v2))=true /\
 is_zero(Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q')(ActualRegisterLane.ActualRegisterLane.lane_store v3))=true.
Proof.
 move=> Enqueue.
 have [Response _]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices pp p0 older ip sp i0 s0 vp v0 Enqueue.
 rewrite (response_same_backend v0)in Response.
 have [One[Two Three]]:=DUTMemoryBackendCooldown.DUTMemoryBackendCooldown.backend_consumed_cooldown choices pp p0 p1 p2 p3 older ip sp i0 s0 i1 s1 i2 s2 i3 s3 vp v0 v1 v2 v3 Response.
 rewrite -(response_same_backend v1)in One. rewrite -(response_same_backend v2)in Two. rewrite -(response_same_backend v3)in Three.
 split;first exact(response_zero_no_enqueue q' choices p0 p1 sp i0 s0 i1 s1 v0 v1 One).
 split;first exact(response_zero_no_enqueue q' choices p1 p2 s0 i1 s1 i2 s2 v1 v2 Two).
 exact(response_zero_no_enqueue q' choices p2 p3 s1 i2 s2 i3 s3 v2 v3 Three).
Qed.
Print Assumptions accepted_cooldown.
End DUTMemoryReportCooldown.
