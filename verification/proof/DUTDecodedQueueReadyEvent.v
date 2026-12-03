From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTAddOperandDecodeFlow DUTQueueOperandPushEvent DUTQueueReadyFlow DUTQueueReadyContract DUTQueueConstantControlWire DUTDecodedQueueSingleLaneEvent.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=DUTQueueConstantControlWire.QueueConstantControlWire.
Theorem decoded_queue_zero_pointers_push_event choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_operand_decoder_frontier ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (314%num) (V.C.current_values(V.view_state view))=from_nat 2 0 ->
 Store.acc (312%num) (V.C.current_values(V.view_state view))=from_nat 2 0 ->
 Store.acc (2223%num) (V.C.current_values(V.view_state view))=[::true] ->
 queue_operand_push_event (V.C.current_values(V.view_state view)).
Proof.
 move=> Decoded Head Tail Valid.
 have Inactive:=C.control_2221_false view.
 have Values:forall identifier typ word,
 List.In (identifier,(typ,word)) (queue_ready_equal_frontier false false true false) ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word.
 { move=> identifier typ word Member.
   cbn[queue_ready_equal_frontier List.In] in Member.
   repeat destruct Member as [Equal|Member]; try contradiction; inversion Equal; subst; assumption. }
 have [Ready0 Ready1]:=queue_equal_pointer_ready choices phase previous inputs states view false false true false Values.
 exact (decoded_queue_operand_push_event_single_lane choices phase previous inputs states view Decoded Head Ready0 Ready1 Valid).
Qed.
Print Assumptions decoded_queue_zero_pointers_push_event.
