From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryReportCooldown MemoryQueueHistory.
Module DUTMemoryReportCooldownPrefix.
Lemma zero_no_enqueue q {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=false.
Proof.
 intros Zero.
 change(lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false).
 destruct(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit rest];first reflexivity.
 rewrite is_zero_cons in Zero. move/andP:Zero=>[/eqP Head _]. subst bit.
 exact(lsb_joinlsb false rest).
Qed.
Theorem backend_next_idle choices pp p0 p1 older ip sp i0 s0 i1 s1
 (vp:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pp older ip sp)
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 sp i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false;false;false] /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true.
Proof.
 intros Active.
 have Width:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_width_three vp.
 have Carry0:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.current_carry choices pp p0 older ip sp i0 s0 vp v0 DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.CacheState.
 cbn[DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.reg]in Carry0.
 have Size:size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=3.
 { rewrite Carry0. exact Width. }
 have Fire:=DUTMemoryBackendCacheConsumption.DUTMemoryBackendCacheConsumption.backend_response_consumed v0 Active.
 have Idle:=DUTMemoryCacheConsumeIdle.DUTMemoryCacheConsumeIdle.consumed_idle v0 Size Fire.
 have Carry1:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.current_carry choices p0 p1 sp i0 s0 i1 s1 v0 v1 DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.CacheState.
 cbn[DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.reg]in Carry1.
 have Word1:Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false;false;false].
 { rewrite Carry1. exact Idle. }
 have CacheZero:is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true.
 { apply(DUTMemoryCacheCooldown.DUTMemoryCacheCooldown.small_disables_response v1). rewrite Word1. left. reflexivity. }
 exact(conj Word1(DUTMemoryBackendCooldown.DUTMemoryBackendCooldown.cache_response_zero v1 CacheZero)).
Qed.
Theorem accepted_next_no_enqueue q q' choices pp p0 p1 older ip sp i0 s0 i1 s1
 (vp:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pp older ip sp)
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 sp i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=false.
Proof.
 intros Accepted.
 have[Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices pp p0 older ip sp i0 s0 vp v0 Accepted.
 rewrite(DUTMemoryReportCooldown.DUTMemoryReportCooldown.response_same_backend v0)in Response.
 have[Word One]:=backend_next_idle choices pp p0 p1 older ip sp i0 s0 i1 s1 vp v0 v1 Response.
 rewrite -(DUTMemoryReportCooldown.DUTMemoryReportCooldown.response_same_backend v1)in One.
 exact(zero_no_enqueue q' v1(DUTMemoryReportCooldown.DUTMemoryReportCooldown.response_zero_no_enqueue q' choices p0 p1 sp i0 s0 i1 s1 v0 v1 One)).
Qed.
Theorem accepted_two_no_enqueue q q' choices pp p0 p1 p2 older ip sp i0 s0 i1 s1 i2 s2
 (vp:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pp older ip sp)
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 sp i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=false /\
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2))=false.
Proof.
 intros Accepted.
 have One:=accepted_next_no_enqueue q q' choices pp p0 p1 older ip sp i0 s0 i1 s1 vp v0 v1 Accepted.
 have[Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices pp p0 older ip sp i0 s0 vp v0 Accepted.
 rewrite(DUTMemoryReportCooldown.DUTMemoryReportCooldown.response_same_backend v0)in Response.
 have[Word1 Backend1]:=backend_next_idle choices pp p0 p1 older ip sp i0 s0 i1 s1 vp v0 v1 Response.
 have Early:=DUTMemoryCacheCooldown.DUTMemoryCacheCooldown.idle_step_small v1 Word1.
 have Carry2:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.current_carry choices p1 p2 s0 i1 s1 i2 s2 v1 v2 DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.CacheState.
 cbn[DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.reg]in Carry2.
 have Small:List.In(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v2))[::from_nat 3 0;from_nat 3 1;from_nat 3 2;from_nat 3 3;from_nat 3 4].
 { rewrite Carry2. cbn in Early|-*. tauto. }
 have CacheZero:=DUTMemoryCacheCooldown.DUTMemoryCacheCooldown.small_disables_response v2 Small.
 have BackendZero:=DUTMemoryBackendCooldown.DUTMemoryBackendCooldown.cache_response_zero v2 CacheZero.
 rewrite -(DUTMemoryReportCooldown.DUTMemoryReportCooldown.response_same_backend v2)in BackendZero.
 split;first exact One.
 exact(zero_no_enqueue q' v2(DUTMemoryReportCooldown.DUTMemoryReportCooldown.response_zero_no_enqueue q' choices p1 p2 s0 i1 s1 i2 s2 v1 v2 BackendZero)).
Qed.
Print Assumptions accepted_next_no_enqueue.
Print Assumptions accepted_two_no_enqueue.
End DUTMemoryReportCooldownPrefix.
