From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTQueueOperandPushFlow DUTQueueOperandPush DUTQueueOperandCarry.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module P := DUTQueueOperandPush.QueueOperandPush.
Module K := DUTQueueOperandCarry.QueueOperandCarry.
Theorem queue_operand_capture_src1 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)
 (after:V.edge_view choices phase middle inputs states) (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921) ->
 Store.acc identifier (L.lane_store before)=word) ->
 Store.acc (2%num) (L.lane_store before)=[::false] ->
 Store.acc (857%num) (L.lane_store after)=from_nat 1 0.
Proof.
 move=> Values Reset.
 rewrite (K.current_src1 choices first_phase phase older first_inputs middle inputs states before after).
 exact (P.next_src1 choices first_phase older first_inputs middle before w842 w845 w854 w857 w2911 w2913 w2919 w2921 Values Reset).
Qed.
Print Assumptions queue_operand_capture_src1.
Theorem queue_operand_capture_src2 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)
 (after:V.edge_view choices phase middle inputs states) (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921) ->
 Store.acc identifier (L.lane_store before)=word) ->
 Store.acc (2%num) (L.lane_store before)=[::false] ->
 Store.acc (854%num) (L.lane_store after)=from_nat 1 0.
Proof.
 move=> Values Reset.
 rewrite (K.current_src2 choices first_phase phase older first_inputs middle inputs states before after).
 exact (P.next_src2 choices first_phase older first_inputs middle before w842 w845 w854 w857 w2911 w2913 w2919 w2921 Values Reset).
Qed.
Print Assumptions queue_operand_capture_src2.
Theorem queue_operand_capture_rs1 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)
 (after:V.edge_view choices phase middle inputs states) (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921) ->
 Store.acc identifier (L.lane_store before)=word) ->
 Store.acc (2%num) (L.lane_store before)=[::false] ->
 Store.acc (845%num) (L.lane_store after)=from_nat 5 2.
Proof.
 move=> Values Reset.
 rewrite (K.current_rs1 choices first_phase phase older first_inputs middle inputs states before after).
 exact (P.next_rs1 choices first_phase older first_inputs middle before w842 w845 w854 w857 w2911 w2913 w2919 w2921 Values Reset).
Qed.
Print Assumptions queue_operand_capture_rs1.
Theorem queue_operand_capture_rs2 choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)
 (after:V.edge_view choices phase middle inputs states) (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921) ->
 Store.acc identifier (L.lane_store before)=word) ->
 Store.acc (2%num) (L.lane_store before)=[::false] ->
 Store.acc (842%num) (L.lane_store after)=from_nat 5 3.
Proof.
 move=> Values Reset.
 rewrite (K.current_rs2 choices first_phase phase older first_inputs middle inputs states before after).
 exact (P.next_rs2 choices first_phase older first_inputs middle before w842 w845 w854 w857 w2911 w2913 w2919 w2921 Values Reset).
Qed.
Print Assumptions queue_operand_capture_rs2.
