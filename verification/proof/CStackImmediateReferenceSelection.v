From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require CStackImmediateCaptureDecode ReferenceCADDI4SPNSourceFields ReferenceCADDI16SPSourceFields ReferenceCLegalityNodes CRegisterAddReferenceExclusion ReferenceInstructionNormalization ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves.
Module CStackImmediateReferenceSelection.






Definition row op:=match op with CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26257|CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351 end.
Definition guard op:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(row op).
Lemma row_member op:List.In(row op)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct op;[do 48 right|do 49 right];left;reflexivity. Qed.
Lemma selected_partner{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc(match op with CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN=>36063%num|CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP=>40453%num end)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Active.
 have Shape:ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.and_other(row op)=Some(match op with CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN=>36063%num|CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP=>40453%num end) by destruct op;reflexivity.
 have Pending:List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement(row op))(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements(row op)).
 { unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements. rewrite Shape. right;right;left;reflexivity. }
 unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement in Pending. rewrite Shape in Pending.
 have Equation:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view(row op)_ _(row_member op)Pending.
 have TL:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type(row op)view(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id(row op))(row_member op)(or_introl Logic.eq_refl).
 have TR:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type(row op)view _ (row_member op)ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.type_targets;rewrite Shape;right;right;left;reflexivity).
 exact(proj2(ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view _ _ _ TL TR Equation Active)).
Qed.
Lemma from_low_match op word:
 andB(low 32 word)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op) ->
 CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.literal op==low 64(andB word(CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.mask op)).
Proof.
 move=>Match. apply/eqP.
 have Mask:CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.mask op=zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))by destruct op;reflexivity.
 have Literal:CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.literal op=zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op))by destruct op;reflexivity.
 have Width:size(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))=32 by destruct op;reflexivity.
 rewrite Mask Literal DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Total:size(zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op)))=64 by rewrite size_zext Width.
 have Keep:low 64(zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op)))=zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op)) by rewrite -{1}Total low_size.
 rewrite Keep(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))Width)Match. reflexivity.
Qed.
Theorem active_instruction{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 cbn zeta in Decode.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - destruct op.
   + have Partner:=selected_partner view CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN Active.
     rewrite(ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_36063 view)Decode in Partner. vm_compute in Partner. discriminate Partner.
   + have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(row CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP)view(row_member CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP)(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view(row CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP)(row_member CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP)Active).
     rewrite Decode in Match. vm_compute in Match. discriminate Match.
 - split;first exact Valid.
   destruct op;[exact(ReferenceCADDI4SPNSourceFields.ReferenceCADDI4SPNSourceFields.decoded_raw view Active Valid)|exact(ReferenceCADDI16SPSourceFields.ReferenceCADDI16SPSourceFields.decoded_raw view Active Valid)].
Qed.
Theorem selected_raw_pattern{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.pattern op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active Valid.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(row op)view(row_member op)(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view(row op)(row_member op)Active).
 have Decode:Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { destruct op;[exact(ReferenceCADDI4SPNSourceFields.ReferenceCADDI4SPNSourceFields.decoded_raw view Active Valid)|exact(ReferenceCADDI16SPSourceFields.ReferenceCADDI16SPSourceFields.decoded_raw view Active Valid)]. }
 rewrite Decode in Match. unfold CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.pattern. rewrite(from_low_match op _ Match).
 destruct op;last reflexivity.
 have Partner:=selected_partner view CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN Active.
 rewrite(ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_36063 view)Decode in Partner.
 case NZ:(extract 12 5(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=zeros 8);first reflexivity.
 rewrite NZ in Partner. discriminate Partner.
Qed.
End CStackImmediateReferenceSelection.
