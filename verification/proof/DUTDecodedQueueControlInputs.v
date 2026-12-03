From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTAddDecoderFlow DUTAddDecoderOutputs DUTQueueControlInputWire.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module W:=DUTQueueControlInputWire.QueueControlInputWire.
Theorem decoded_queue_control_inputs choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_decoder_frontier ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (3346%num) (V.C.current_values(V.view_state view))=from_nat 7 64 /\
 Store.acc (3347%num) (V.C.current_values(V.view_state view))=from_nat 3 0 /\
 Store.acc (3342%num) (V.C.current_values(V.view_state view))=from_nat 5 1 /\
 Store.acc (3343%num) (V.C.current_values(V.view_state view))=[::true] /\
 Store.acc (3388%num) (V.C.current_values(V.view_state view))=from_nat 64 3211443.
Proof.
 move=> Values.
 have [Op [Fu [Dest Wen]]]:=dut_add_decoder_outputs_in_view choices phase previous inputs states view Values.
 have Inst:Store.acc (48390%num) (V.C.current_values(V.view_state view))=from_nat 64 3211443.
 { apply (Values (48390%num) (Fuint 64) (from_nat 64 3211443)).
   cbn[dut_add_decoder_frontier List.In];tauto. }
 repeat split.
 - exact (W.control_input_3346 view Op).
 - exact (W.control_input_3347 view Fu).
 - exact (W.control_input_3342 view Dest).
 - exact (W.control_input_3343 view Wen).
 - exact (W.control_input_3388 view Inst).
Qed.
Print Assumptions decoded_queue_control_inputs.
