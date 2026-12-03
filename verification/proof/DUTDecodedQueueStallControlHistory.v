From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTQueueADDControlHistory DUTAddDecoderFlow DUTDecodedQueueControlEvent DUTQueueTailStallFlow DUTQueueTailStallCycles.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Theorem decoded_queue_stalled_add_controls_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) ready0 ready1 valid0 valid1 f0 f2 f3 :
 (valid0 && ready0)=false -> (valid1 && ready1)=false ->
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_decoder_frontier ->
 Store.acc identifier (L.lane_store v0)=word) ->
 Store.acc (314%num) (L.lane_store v0)=from_nat 2 0 ->
 Store.acc (2223%num) (L.lane_store v0)=[::true] ->
 Store.acc (2%num) (L.lane_store v0)=[::false] ->
 (forall identifier typ word, List.In (identifier,(typ,word))
 (queue_tail_stall_frontier false false ready0 ready1 valid0 valid1 f0 f2 f3) ->
 Store.acc identifier (L.lane_store v0)=word) ->
 is_zero(Store.acc (8324%num) (L.lane_store v1))=false ->
 Store.acc (41617%num) (L.lane_store v2)=from_nat 7 64 /\
 Store.acc (7967%num) (L.lane_store v2)=from_nat 3 0 /\
 Store.acc (7962%num) (L.lane_store v2)=from_nat 5 1 /\
 Store.acc (7963%num) (L.lane_store v2)=[::true] /\
 Store.acc (7678%num) (L.lane_store v2)=from_nat 64 3211443.
Proof.
 move=> No0 No1 Decoded Head Valid Reset TailValues Capture.
 have Tail:Store.acc (312%num) (L.lane_store v0)=from_nat 2 0.
 { apply (TailValues (312%num) (Fuint 2) [::false;false]).
   cbn[queue_tail_stall_frontier List.In];tauto. }
 have Event:=decoded_control_queue_event choices p0 older i0 s0 v0 Decoded Head Tail Valid.
 have Hold:=queue_tail_stall_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1
   false false ready0 ready1 valid0 valid1 f0 f2 f3 No0 No1 TailValues Reset.
 have AfterTail:Store.acc (312%num) (L.lane_store v1)=[::false;false] by rewrite Hold Tail.
 exact (queue_add_controls_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
   v0 v1 v2 Event Reset AfterTail Capture).
Qed.
Print Assumptions decoded_queue_stalled_add_controls_three_views.
