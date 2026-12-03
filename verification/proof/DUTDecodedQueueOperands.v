From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTAddOperandDecodeFlow DUTAddOperandDecodeOutputs DUTQueueOperandInputWire.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module W := DUTQueueOperandInputWire.QueueOperandInputWire.
Theorem decoded_queue_operand_3349 choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_operand_decoder_frontier ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (3349%num) (V.C.current_values(V.view_state view))=from_nat 1 0.
Proof.
 move=> Values.
 apply (W.input_operand_3349_from_decoder view).
 exact (operand_decode_output_48465 choices phase previous inputs states view Values).
Qed.
Print Assumptions decoded_queue_operand_3349.
Theorem decoded_queue_operand_3348 choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_operand_decoder_frontier ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (3348%num) (V.C.current_values(V.view_state view))=from_nat 1 0.
Proof.
 move=> Values.
 apply (W.input_operand_3348_from_decoder view).
 exact (operand_decode_output_48464 choices phase previous inputs states view Values).
Qed.
Print Assumptions decoded_queue_operand_3348.
Theorem decoded_queue_operand_3345 choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_operand_decoder_frontier ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (3345%num) (V.C.current_values(V.view_state view))=from_nat 5 2.
Proof.
 move=> Values.
 apply (W.input_operand_3345_from_decoder view).
 exact (operand_decode_output_48461 choices phase previous inputs states view Values).
Qed.
Print Assumptions decoded_queue_operand_3345.
Theorem decoded_queue_operand_3344 choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_operand_decoder_frontier ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (3344%num) (V.C.current_values(V.view_state view))=from_nat 5 3.
Proof.
 move=> Values.
 apply (W.input_operand_3344_from_decoder view).
 exact (operand_decode_output_48460 choices phase previous inputs states view Values).
Qed.
Print Assumptions decoded_queue_operand_3344.
