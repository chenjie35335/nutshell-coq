From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTAddOperandDecodeFlow DUTDecodedQueueOperands DUTQueueOperandPushEvent.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem decoded_queue_operand_push_event choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_operand_decoder_frontier ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (314%num) (V.C.current_values(V.view_state view))=from_nat 2 0 ->
 Store.acc (1332%num) (V.C.current_values(V.view_state view))=from_nat 1 1 ->
 Store.acc (1330%num) (V.C.current_values(V.view_state view))=from_nat 1 1 ->
 Store.acc (2221%num) (V.C.current_values(V.view_state view))=from_nat 1 0 ->
 Store.acc (2223%num) (V.C.current_values(V.view_state view))=from_nat 1 1 ->
 queue_operand_push_event (V.C.current_values(V.view_state view)).
Proof.
 move=> Decoded Head Valid0 Valid1 Select0 Select1.
 have Port3349:=decoded_queue_operand_3349 choices phase previous inputs states view Decoded.
 have Port3348:=decoded_queue_operand_3348 choices phase previous inputs states view Decoded.
 have Port3345:=decoded_queue_operand_3345 choices phase previous inputs states view Decoded.
 have Port3344:=decoded_queue_operand_3344 choices phase previous inputs states view Decoded.
 move=> identifier typ word Member.
 cbn[queue_operand_push_event_fields List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; inversion Equal; subst; assumption.
Qed.
Print Assumptions decoded_queue_operand_push_event.
