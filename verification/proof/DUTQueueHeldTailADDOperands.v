From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTQueueOperandPushEvent DUTQueuePushADDOperands DUTQueueTailHoldFlow DUTQueueTailHoldCycles.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Theorem queue_push_with_held_tail_to_add_operands choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) ex1 wb1 ex2 wb2 ready0 ready1 f0 f2 f3 :
 queue_operand_push_event (L.lane_store v0) ->
 Store.acc (2%num) (L.lane_store v0)=[::false] ->
 (forall identifier typ word, List.In (identifier,(typ,word))
   (queue_tail_hold_frontier false false ready0 ready1 f0 f2 f3) ->
   Store.acc identifier (L.lane_store v0)=word) ->
 is_zero(Store.acc (8324%num) (L.lane_store v1))=false ->
 Store.acc (46007%num) (L.lane_store v1)=[::ex1] ->
 Store.acc (46181%num) (L.lane_store v1)=[::wb1] ->
 Store.acc (46006%num) (L.lane_store v1)=[::ex2] ->
 Store.acc (46130%num) (L.lane_store v1)=[::wb2] ->
 Store.acc (41619%num) (L.lane_store v2)=low 64
 (if ex1 then Store.acc (8017%num) (L.lane_store v1)
 else if wb1 then Store.acc (8025%num) (L.lane_store v1)
 else Store.acc (45960%num) (L.lane_store v1)) /\
 Store.acc (41618%num) (L.lane_store v2)=low 64
 (if ex2 then Store.acc (8017%num) (L.lane_store v1)
 else if wb2 then Store.acc (8025%num) (L.lane_store v1)
 else Store.acc (45957%num) (L.lane_store v1)).
Proof.
 move=> Event Reset TailValues Capture Ex1 Wb1 Ex2 Wb2.
 have Hold:=queue_tail_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1
   false false ready0 ready1 f0 f2 f3 TailValues Reset.
 have Tail:Store.acc (312%num) (L.lane_store v1)=[::false;false].
 { rewrite Hold. apply (TailValues (312%num) (Fuint 2) [::false;false]).
   cbn[queue_tail_hold_frontier List.In];tauto. }
 exact (queue_push_to_add_operands choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
   v0 v1 v2 ex1 wb1 ex2 wb2 Event Reset Tail Capture Ex1 Wb1 Ex2 Wb2).
Qed.
Print Assumptions queue_push_with_held_tail_to_add_operands.
