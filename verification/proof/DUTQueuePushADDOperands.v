From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTQueueOperandPushEvent DUTQueueOperandCapture DUTQueueADDOperandHistory.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Theorem queue_push_to_add_operands choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) ex1 wb1 ex2 wb2 :
 queue_operand_push_event (L.lane_store v0) ->
 Store.acc (2%num) (L.lane_store v0)=[::false] ->
 Store.acc (312%num) (L.lane_store v1)=[::false;false] ->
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
 move=> Event Reset Tail Capture Ex1 Wb1 Ex2 Wb2.
 have Values:=queue_operand_actual_frontier_values _ Event.
 have src1:=queue_operand_capture_src1 choices p0 p1 older i0 s0 i1 s1 v0 v1 (Store.acc (842%num) (L.lane_store v0)) (Store.acc (845%num) (L.lane_store v0)) (Store.acc (854%num) (L.lane_store v0)) (Store.acc (857%num) (L.lane_store v0)) (Store.acc (2911%num) (L.lane_store v0)) (Store.acc (2913%num) (L.lane_store v0)) (Store.acc (2919%num) (L.lane_store v0)) (Store.acc (2921%num) (L.lane_store v0)) Values Reset.
 have src2:=queue_operand_capture_src2 choices p0 p1 older i0 s0 i1 s1 v0 v1 (Store.acc (842%num) (L.lane_store v0)) (Store.acc (845%num) (L.lane_store v0)) (Store.acc (854%num) (L.lane_store v0)) (Store.acc (857%num) (L.lane_store v0)) (Store.acc (2911%num) (L.lane_store v0)) (Store.acc (2913%num) (L.lane_store v0)) (Store.acc (2919%num) (L.lane_store v0)) (Store.acc (2921%num) (L.lane_store v0)) Values Reset.
 have rs1:=queue_operand_capture_rs1 choices p0 p1 older i0 s0 i1 s1 v0 v1 (Store.acc (842%num) (L.lane_store v0)) (Store.acc (845%num) (L.lane_store v0)) (Store.acc (854%num) (L.lane_store v0)) (Store.acc (857%num) (L.lane_store v0)) (Store.acc (2911%num) (L.lane_store v0)) (Store.acc (2913%num) (L.lane_store v0)) (Store.acc (2919%num) (L.lane_store v0)) (Store.acc (2921%num) (L.lane_store v0)) Values Reset.
 have rs2:=queue_operand_capture_rs2 choices p0 p1 older i0 s0 i1 s1 v0 v1 (Store.acc (842%num) (L.lane_store v0)) (Store.acc (845%num) (L.lane_store v0)) (Store.acc (854%num) (L.lane_store v0)) (Store.acc (857%num) (L.lane_store v0)) (Store.acc (2911%num) (L.lane_store v0)) (Store.acc (2913%num) (L.lane_store v0)) (Store.acc (2919%num) (L.lane_store v0)) (Store.acc (2921%num) (L.lane_store v0)) Values Reset.
 split.
 - exact (queue_add_left_operand_two_views choices p1 p2 s0 i1 s1 i2 s2 v1 v2 ex1 wb1 ex2 wb2 Capture Tail src1 src2 rs1 rs2 Ex1 Wb1 Ex2 Wb2).
 - exact (queue_add_right_operand_two_views choices p1 p2 s0 i1 s1 i2 s2 v1 v2 ex1 wb1 ex2 wb2 Capture Tail src1 src2 rs1 rs2 Ex1 Wb1 Ex2 Wb2).
Qed.
Print Assumptions queue_push_to_add_operands.
