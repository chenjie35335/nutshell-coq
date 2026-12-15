From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCADDI4SPNImmediate ReferenceCADDI16SPImmediate CStackImmediateLookup CStackImmediateReferenceSelection.
Module CStackImmediateReferenceValues.





Definition immediate_node op:VarOrder.T:=match op with CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN=>26329%num|CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP=>26361%num end.
Lemma immediate_size op word:size(CStackImmediateLookup.CStackImmediateLookup.immediate op word)=64.
Proof.
 destruct op.
 - change(size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn word)=64).
   rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50047 word).
 - change(size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp word)=64).
   rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50049 word).
Qed.
Theorem actual_immediate{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc(immediate_node op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=CStackImmediateLookup.CStackImmediateLookup.immediate op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[_ Decode]:=CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.active_instruction view op Active.
 destruct op.
 - rewrite(ReferenceCADDI4SPNImmediate.ReferenceCADDI4SPNImmediate.actual_immediate view)Decode. reflexivity.
 - rewrite(ReferenceCADDI16SPImmediate.ReferenceCADDI16SPImmediate.actual_immediate view)Decode. reflexivity.
Qed.
End CStackImmediateReferenceValues.
