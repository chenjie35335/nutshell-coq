From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane ScoreboardSetMask
 ScoreboardOnehotBits ScoreboardBusyBitView ScoreboardBusyBindings.
Module ScoreboardCaptureSetsBusy.



Theorem capture_sets_next_busy choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = false ->
 0 < to_nat (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) ->
 nth false (Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)))
   (to_nat (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))) = true.
Proof.
 move=> Reset Flush Capture Positive.
 have [Width Alias] := ScoreboardSetMask.ScoreboardSetMask.issue_rd_views v1.
 have RDWidth : size (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = 5 by rewrite Alias.
 have Bound := to_nat_bounded (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)).
 rewrite RDWidth in Bound.
 apply (ScoreboardBusyBitView.ScoreboardBusyBitView.busy_next_set_wins
   choices p0 p1 older i0 s0 i1 s1 v0 v1 _ Reset Flush Positive Bound).
 rewrite (ScoreboardSetMask.ScoreboardSetMask.capture_sets_issue_destination v1 Capture).
 exact (ScoreboardOnehotBits.ScoreboardOnehotBits.onehot_destination _ RDWidth).
Qed.
Theorem capture_sets_busy_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = false ->
 0 < to_nat (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) ->
 nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2))
   (to_nat (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))) = true.
Proof.
 move=> Reset Flush Capture Positive.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v2 (45968%num) 32 (8145%num)
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_prefix
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_suffix
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1)
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_split
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_after
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_pending_frame.
 rewrite Carry.
 exact (capture_sets_next_busy choices p0 p1 older i0 s0 i1 s1 v0 v1 Reset Flush Capture Positive).
Qed.
Print Assumptions capture_sets_next_busy.
Print Assumptions capture_sets_busy_three_views.
End ScoreboardCaptureSetsBusy.
