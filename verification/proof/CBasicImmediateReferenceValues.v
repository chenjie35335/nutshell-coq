From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCADDIImmediatePayload ReferenceCLIImmediate ReferenceCLUIActualImmediate CBasicImmediateLookup.
Module CBasicImmediateReferenceValues.





Definition immediate_node op:VarOrder.T:=match op with CBasicImmediateSelection.CBasicImmediateSelection.CADDI=>26457%num|CBasicImmediateSelection.CBasicImmediateSelection.CLI=>23896%num|CBasicImmediateSelection.CBasicImmediateSelection.CLUI=>26581%num end.
Lemma immediate_size op word:size(CBasicImmediateLookup.CBasicImmediateLookup.immediate op word)=64.
Proof.
 destruct op.
 - by rewrite /CBasicImmediateLookup.CBasicImmediateLookup.immediate /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi_payload size_sext size_cat !size_extract.
 - by rewrite /CBasicImmediateLookup.CBasicImmediateLookup.immediate /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li_payload size_sext size_cat !size_extract.
 - by rewrite /CBasicImmediateLookup.CBasicImmediateLookup.immediate /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui_payload size_sext(size_cat(nseq 12 false)(cat(extract 6 2 word)(extract 12 12 word)))(size_cat(extract 6 2 word)(extract 12 12 word))size_nseq !size_extract.
Qed.

Theorem actual_immediate {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(immediate_node op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=CBasicImmediateLookup.CBasicImmediateLookup.immediate op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct op.
 - move=>Active. have[_ Value]:=ReferenceCADDIImmediatePayload.ReferenceCADDIImmediatePayload.actual_typed_immediate view.
   have[_ Decode]:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.active_instruction view CBasicImmediateSelection.CBasicImmediateSelection.CADDI Active. rewrite Value Decode. reflexivity.
 - exact(ReferenceCLIImmediate.ReferenceCLIImmediate.actual_immediate view).
 - exact(ReferenceCLUIActualImmediate.ReferenceCLUIActualImmediate.actual_result view).
Qed.
End CBasicImmediateReferenceValues.
