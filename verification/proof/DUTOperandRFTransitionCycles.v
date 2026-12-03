From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTOperandRFTransition DUTOperandRFCarry DUTOperandRFWidths.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module K:=DUTOperandRFCarry.OperandRFCarry.
Module C:=LoCircuit.LoCircuit.
Theorem rs1_transition_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) :
 Store.acc (45960%num)(L.lane_store v2) =
 (if is_zero(Store.acc (8144%num)(L.lane_store v1)) then
   if is_zero(Store.acc (8029%num)(L.lane_store v1)) then Store.acc (45960%num)(L.lane_store v1)
   else if Store.acc (8027%num)(L.lane_store v1) == from_nat 5 2
        then C.fit (Fuint 64)(Store.acc (8025%num)(L.lane_store v1))
        else Store.acc (45960%num)(L.lane_store v1)
  else from_nat 64 0).
Proof.
 rewrite (K.current_rs1 choices p1 p2 s0 i1 s1 i2 s2 v1 v2).
 apply (rs1_register_transition choices p1 s0 i1 s1 v1).
 exact (rs1_current_width choices p0 p1 older i0 s0 i1 s1 v0 v1).
Qed.
Print Assumptions rs1_transition_three_views.
Theorem rs2_transition_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) :
 Store.acc (45957%num)(L.lane_store v2) =
 (if is_zero(Store.acc (8144%num)(L.lane_store v1)) then
   if is_zero(Store.acc (8029%num)(L.lane_store v1)) then Store.acc (45957%num)(L.lane_store v1)
   else if Store.acc (8027%num)(L.lane_store v1) == from_nat 5 3
        then C.fit (Fuint 64)(Store.acc (8025%num)(L.lane_store v1))
        else Store.acc (45957%num)(L.lane_store v1)
  else from_nat 64 0).
Proof.
 rewrite (K.current_rs2 choices p1 p2 s0 i1 s1 i2 s2 v1 v2).
 apply (rs2_register_transition choices p1 s0 i1 s1 v1).
 exact (rs2_current_width choices p0 p1 older i0 s0 i1 s1 v0 v1).
Qed.
Print Assumptions rs2_transition_three_views.
