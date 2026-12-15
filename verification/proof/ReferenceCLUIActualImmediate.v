From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCLUIImmediatePayload CBasicImmediateReferenceSelection ReferenceBitwiseImmediateI.
Module ReferenceCLUIActualImmediate.


Theorem actual_result {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 26510%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 26581%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[WireType Value]:=ReferenceCLUIImmediatePayload.ReferenceCLUIImmediatePayload.actual_typed_immediate view.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(309,49)26581%num 26582%num 64 Logic.eq_refl Logic.eq_refl WireType)Value.
 have Width:size(sext 46(cat(nseq 12 false)(cat(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))))=64.
 { set word:=Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
   by rewrite size_sext(size_cat(nseq 12 false)(cat(extract 6 2 word)(extract 12 12 word)))(size_cat(extract 6 2 word)(extract 12 12 word))size_nseq !size_extract. }
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width).
 have[_ Decode]:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.active_instruction view CBasicImmediateSelection.CBasicImmediateSelection.CLUI Active.
 rewrite Decode. reflexivity.
Qed.
End ReferenceCLUIActualImmediate.
