From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCADDIImmediatePayload ReferenceCLIImmediate ReferenceCLUIActualImmediate CBasicImmediateLookup.
Module CBasicImmediateReferenceValues.
Module O:=CBasicImmediateSelection.CBasicImmediateSelection.
Module F:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.
Module D:=CBasicImmediateLookup.CBasicImmediateLookup.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition immediate_node op:VarOrder.T:=match op with O.CADDI=>26457%num|O.CLI=>23896%num|O.CLUI=>26581%num end.
Lemma immediate_size op word:size(D.immediate op word)=64.
Proof.
 destruct op.
 - by rewrite /D.immediate /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi_payload size_sext size_cat !size_extract.
 - by rewrite /D.immediate /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li_payload size_sext size_cat !size_extract.
 - by rewrite /D.immediate /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui_payload size_sext(size_cat(nseq 12 false)(cat(extract 6 2 word)(extract 12 12 word)))(size_cat(extract 6 2 word)(extract 12 12 word))size_nseq !size_extract.
Qed.

Theorem actual_immediate {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->
 Store.acc(immediate_node op)(L.lane_store view)=D.immediate op(Store.acc 9773%num(L.lane_store view)).
Proof.
 destruct op.
 - move=>Active. have[_ Value]:=ReferenceCADDIImmediatePayload.ReferenceCADDIImmediatePayload.actual_typed_immediate view.
   have[_ Decode]:=F.active_instruction view O.CADDI Active. rewrite Value Decode. reflexivity.
 - exact(ReferenceCLIImmediate.ReferenceCLIImmediate.actual_immediate view).
 - exact(ReferenceCLUIActualImmediate.ReferenceCLUIActualImmediate.actual_result view).
Qed.
End CBasicImmediateReferenceValues.
