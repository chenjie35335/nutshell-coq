From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTOperandRFWriteRegister DUTOperandRFCarry.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module K:=DUTOperandRFCarry.OperandRFCarry.
Module C:=LoCircuit.LoCircuit.
Theorem rs1_enabled_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1) :
 Store.acc (8027%num)(L.lane_store v0)=from_nat 5 2 ->
 is_zero(Store.acc (8144%num)(L.lane_store v0))=true ->
 is_zero(Store.acc (8029%num)(L.lane_store v0))=false ->
 Store.acc (45960%num)(L.lane_store v1)=C.fit (Fuint 64)(Store.acc (8025%num)(L.lane_store v0)).
Proof.
 move=> Destination Reset Write.
 rewrite (K.current_rs1 choices p0 p1 older i0 s0 i1 s1 v0 v1).
 exact (next_rs1_enabled_write choices p0 older i0 s0 v0 Destination Reset Write).
Qed.
Print Assumptions rs1_enabled_two_views.
Theorem rs2_enabled_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1) :
 Store.acc (8027%num)(L.lane_store v0)=from_nat 5 3 ->
 is_zero(Store.acc (8144%num)(L.lane_store v0))=true ->
 is_zero(Store.acc (8029%num)(L.lane_store v0))=false ->
 Store.acc (45957%num)(L.lane_store v1)=C.fit (Fuint 64)(Store.acc (8025%num)(L.lane_store v0)).
Proof.
 move=> Destination Reset Write.
 rewrite (K.current_rs2 choices p0 p1 older i0 s0 i1 s1 v0 v1).
 exact (next_rs2_enabled_write choices p0 older i0 s0 v0 Destination Reset Write).
Qed.
Print Assumptions rs2_enabled_two_views.
