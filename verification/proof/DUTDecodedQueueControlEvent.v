From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTAddDecoderFlow DUTDecodedQueueControlInputs DUTQueueReadyFlow DUTQueueReadyContract DUTQueueConstantControlWire DUTQueueSlot0Branch FieldValueFacts.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=DUTQueueConstantControlWire.QueueConstantControlWire.
Module Q:=DUTQueueSlot0Branch.QueueSlot0Branch.
Theorem decoded_control_queue_event choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states) :
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_decoder_frontier ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word) ->
 Store.acc (314%num) (V.C.current_values(V.view_state view))=from_nat 2 0 ->
 Store.acc (312%num) (V.C.current_values(V.view_state view))=from_nat 2 0 ->
 Store.acc (2223%num) (V.C.current_values(V.view_state view))=[::true] ->
 Q.port0_add_event (V.C.current_values(V.view_state view)).
Proof.
 move=> Decoded Head Tail Valid.
 have [Op [Fu [Dest [Wen Inst]]]]:=decoded_queue_control_inputs choices phase previous inputs states view Decoded.
 have Inactive:=C.control_2221_false view.
 have Values:forall identifier typ word,
 List.In (identifier,(typ,word)) (queue_ready_equal_frontier false false true false) ->
 Store.acc identifier (V.C.current_values(V.view_state view))=word.
 { move=> identifier typ word Member.
   cbn[queue_ready_equal_frontier List.In] in Member.
   repeat destruct Member as [Equal|Member]; try contradiction; inversion Equal; subst; assumption. }
 have [Ready0 Ready1]:=queue_equal_pointer_ready choices phase previous inputs states view false false true false Values.
 have Fields:List.Forall (field_value (fun id=>Store.acc id (V.C.current_values(V.view_state view)))) Q.port0_add_values.
 { unfold Q.port0_add_values.
   apply field_values_cons; [exact Head|].
   apply field_values_cons; [exact Ready0|].
   apply field_values_cons; [exact Ready1|].
   apply field_values_cons; [exact Inactive|].
   apply field_values_cons; [exact Valid|].
   apply field_values_cons; [exact Dest|].
   apply field_values_cons; [exact Wen|].
   apply field_values_cons; [exact Op|].
   apply field_values_cons; [exact Fu|].
   apply field_values_cons; [exact Inst|].
   constructor. }
 move=> identifier typ word Member.
 exact (field_values_lookup _ _ _ _ _ Fields Member).
Qed.
Print Assumptions decoded_control_queue_event.
