From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTQueueTailStallFlow DUTQueueTailStallRegister DUTQueueTailCarry.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module H:=DUTQueueTailStallRegister.QueueTailStallRegister.
Module K:=DUTQueueTailCarry.QueueTailCarry.
Theorem queue_tail_stall_two_views choices pbefore pafter older i0 s0 i1 s1
 (before:V.edge_view choices pbefore older i0 s0)
 (after:V.edge_view choices pafter s0 i1 s1) p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 :
 (valid0 && ready0)=false -> (valid1 && ready1)=false ->
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_tail_stall_frontier p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3) ->
 Store.acc identifier (L.lane_store before)=word) ->
 Store.acc (2%num) (L.lane_store before)=[::false] ->
 Store.acc (312%num) (L.lane_store after)=Store.acc (312%num) (L.lane_store before).
Proof.
 move=> No0 No1 Values Reset.
 rewrite (K.current_tail choices pbefore pafter older i0 s0 i1 s1 before after).
 rewrite (H.next_tail_stall choices pbefore older i0 s0 before p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 No0 No1 Values Reset).
 symmetry. apply (Values (312%num) (Fuint 2) [::p0;p1]).
 cbn[queue_tail_stall_frontier List.In];tauto.
Qed.
Print Assumptions queue_tail_stall_two_views.
