From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTOperandRFHoldRegister DUTOperandRFCarry DUTOperandRFWidths.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module K:=DUTOperandRFCarry.OperandRFCarry.
Theorem rs1_disabled_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1) :
 size(Store.acc (45960%num)(L.lane_store v0))=64 ->
 is_zero(Store.acc (8144%num)(L.lane_store v0))=true ->
 is_zero(Store.acc (8029%num)(L.lane_store v0))=true ->
 Store.acc (45960%num)(L.lane_store v1)=Store.acc (45960%num)(L.lane_store v0).
Proof.
 move=> Width Reset Write.
 rewrite (K.current_rs1 choices p0 p1 older i0 s0 i1 s1 v0 v1).
 exact (next_rs1_disabled_hold choices p0 older i0 s0 v0 Width Reset Write).
Qed.
Print Assumptions rs1_disabled_two_views.
Theorem rs2_disabled_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1) :
 size(Store.acc (45957%num)(L.lane_store v0))=64 ->
 is_zero(Store.acc (8144%num)(L.lane_store v0))=true ->
 is_zero(Store.acc (8029%num)(L.lane_store v0))=true ->
 Store.acc (45957%num)(L.lane_store v1)=Store.acc (45957%num)(L.lane_store v0).
Proof.
 move=> Width Reset Write.
 rewrite (K.current_rs2 choices p0 p1 older i0 s0 i1 s1 v0 v1).
 exact (next_rs2_disabled_hold choices p0 older i0 s0 v0 Width Reset Write).
Qed.
Print Assumptions rs2_disabled_two_views.
Theorem rs1_disabled_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) :
 is_zero(Store.acc (8144%num)(L.lane_store v1))=true ->
 is_zero(Store.acc (8029%num)(L.lane_store v1))=true ->
 Store.acc (45960%num)(L.lane_store v2)=Store.acc (45960%num)(L.lane_store v1).
Proof.
 move=> Reset Write.
 exact (rs1_disabled_two_views choices p1 p2 s0 i1 s1 i2 s2 v1 v2
 (rs1_current_width choices p0 p1 older i0 s0 i1 s1 v0 v1) Reset Write).
Qed.
Print Assumptions rs1_disabled_three_views.
Theorem rs2_disabled_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) :
 is_zero(Store.acc (8144%num)(L.lane_store v1))=true ->
 is_zero(Store.acc (8029%num)(L.lane_store v1))=true ->
 Store.acc (45957%num)(L.lane_store v2)=Store.acc (45957%num)(L.lane_store v1).
Proof.
 move=> Reset Write.
 exact (rs2_disabled_two_views choices p1 p2 s0 i1 s1 i2 s2 v1 v2
 (rs2_current_width choices p0 p1 older i0 s0 i1 s1 v0 v1) Reset Write).
Qed.
Print Assumptions rs2_disabled_three_views.
