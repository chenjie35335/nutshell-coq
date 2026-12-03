From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTAddOperandDecodeFlow DUTDecodedQueueOperands DUTQueueOperandPushEvent DUTDecodedQueuePushEvent DUTQueueConstantControlWire.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem decoded_queue_operand_push_event_single_lane choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_operand_decoder_frontier ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (314%num) (V.C.current_values(V.view_state view))=from_nat 2 0 ->
 Store.acc (1332%num) (V.C.current_values(V.view_state view))=from_nat 1 1 ->
 Store.acc (1330%num) (V.C.current_values(V.view_state view))=from_nat 1 1 ->
 Store.acc (2223%num) (V.C.current_values(V.view_state view))=from_nat 1 1 ->
 queue_operand_push_event (V.C.current_values(V.view_state view)).
Proof.
 move=> Decoded Head Ready0 Ready1 Valid0.
 have Inactive:=DUTQueueConstantControlWire.QueueConstantControlWire.control_2221_false view.
 exact (decoded_queue_operand_push_event choices phase previous inputs states view
   Decoded Head Ready0 Ready1 Inactive Valid0).
Qed.
Print Assumptions decoded_queue_operand_push_event_single_lane.
