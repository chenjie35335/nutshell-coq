From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryReportCooldown EXMemoryReportQueueHistory.
Module EXMemoryReportQueueCooldown.
Lemma quiet_size ev entry labels : MemoryQueueHistory.MemoryQueueHistory.enqueue ev=false ->
 size(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels ev entry labels)<=size labels.
Proof.
 intro Quiet. unfold EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels. rewrite Quiet. case Normal:(MemoryQueueHistory.MemoryQueueHistory.normal ev);last exact(leq0n _).
 rewrite cats0. case Dequeue:(MemoryQueueHistory.MemoryQueueHistory.dequeue ev);last exact(leqnn _).
 destruct labels;cbn;[reflexivity|exact(leqnSn _)].
Qed.
Lemma quiet_three_drain ev1 ev2 ev3 entry1 entry2 entry3 labels :
 MemoryQueueHistory.MemoryQueueHistory.enqueue ev1=false ->MemoryQueueHistory.MemoryQueueHistory.enqueue ev2=false ->MemoryQueueHistory.MemoryQueueHistory.enqueue ev3=false ->
 size labels<=1 ->(MemoryQueueHistory.MemoryQueueHistory.dequeue ev1 || MemoryQueueHistory.MemoryQueueHistory.dequeue ev2 || MemoryQueueHistory.MemoryQueueHistory.dequeue ev3)=true ->
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels ev3 entry3(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels ev2 entry2(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels ev1 entry1 labels))=[::].
Proof.
 move=>Quiet1 Quiet2 Quiet3 Bound Drain.
 unfold EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels. rewrite Quiet1 Quiet2 Quiet3.
 destruct labels as[|label [|extra tail]];try discriminate Bound;
 destruct(MemoryQueueHistory.MemoryQueueHistory.normal ev1),(MemoryQueueHistory.MemoryQueueHistory.normal ev2),(MemoryQueueHistory.MemoryQueueHistory.normal ev3),(MemoryQueueHistory.MemoryQueueHistory.dequeue ev1),(MemoryQueueHistory.MemoryQueueHistory.dequeue ev2),(MemoryQueueHistory.MemoryQueueHistory.dequeue ev3);cbn in Drain|-*;try discriminate;reflexivity.
Qed.
Lemma zero_no_enqueue q choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=false.
Proof.
 intro Zero. change(lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false).
 case Bit:(lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Nonzero:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero _ Bit. rewrite Zero in Nonzero. discriminate.
Qed.
Theorem accepted_quiet_window q q' choices pp p0 p1 p2 p3 older ip sp i0 s0 i1 s1 i2 s2 i3 s3
 (vp:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pp older ip sp)
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 sp i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p3 s2 i3 s3):
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=false /\
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2))=false /\
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v3))=false.
Proof.
 intro Accepted.
 have[One[Two Three]]:=DUTMemoryReportCooldown.DUTMemoryReportCooldown.accepted_cooldown q q' choices pp p0 p1 p2 p3 older ip sp i0 s0 i1 s1 i2 s2 i3 s3 vp v0 v1 v2 v3 Accepted.
 split;first exact(zero_no_enqueue q' _ _ _ _ _ v1 One).
 split;[exact(zero_no_enqueue q' _ _ _ _ _ v2 Two)|exact(zero_no_enqueue q' _ _ _ _ _ v3 Three)].
Qed.
Theorem accepted_window_no_growth q q' choices pp p0 p1 p2 p3 older ip sp i0 s0 i1 s1 i2 s2 i3 s3
 (vp:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pp older ip sp)
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 sp i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p3 s2 i3 s3) entry1 entry2 entry3 labels:
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 size(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels (MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v3)) entry3 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels (MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)) entry2 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels (MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) entry1 (labels))))<=size labels.
Proof.
 intro Accepted.
 have[One[Two Three]]:=accepted_quiet_window q q' choices pp p0 p1 p2 p3 older ip sp i0 s0 i1 s1 i2 s2 i3 s3 vp v0 v1 v2 v3 Accepted.
 have Bound1:=quiet_size (MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) entry1 labels One.
 have Bound2:=quiet_size (MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)) entry2 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels (MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) entry1 (labels)) Two.
 have Bound3:=quiet_size (MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v3)) entry3 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels (MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)) entry2 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels (MemoryQueueHistory.MemoryQueueHistory.event_of q'(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) entry1 (labels))) Three.
 exact(leq_trans Bound3(leq_trans Bound2 Bound1)).
Qed.
Print Assumptions quiet_size.
Print Assumptions quiet_three_drain.
Print Assumptions accepted_quiet_window.
Print Assumptions accepted_window_no_growth.
End EXMemoryReportQueueCooldown.
