From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CBasicImmediateSourceTags CBasicImmediateCaptureDecode CSRRegisterSourceKindWord DUTRawSourceKinds DUTDecodedInstructionSources DUTDestinationControlBindings DUTBitwiseDestinationPorts ImmediatePayloadNodeSemantics CaptureFunction64Fault.
Module CBasicImmediateRawSourceFields.








Lemma low_two op word:CBasicImmediateSelection.CBasicImmediateSelection.pattern op word ->low 2 word=[::true;false].
Proof.
 move=>/andP[Pure _]. change ((CBasicImmediateCaptureDecode.CBasicImmediateCaptureDecode.literal op == low 64 (andB word (CBasicImmediateCaptureDecode.CBasicImmediateCaptureDecode.mask op))) = true) in Pure.
 have Low:=f_equal(low 2)(elimT eqP Pure).
 have Mask:low 2(CBasicImmediateCaptureDecode.CBasicImmediateCaptureDecode.mask op)=ones 2 by destruct op;reflexivity.
 have Literal:low 2(CBasicImmediateCaptureDecode.CBasicImmediateCaptureDecode.literal op)=[::true;false] by destruct op;reflexivity.
 rewrite(low_low _ (Logic.eq_refl true:2<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Literal in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low. exact(Logic.eq_sym Low).
Qed.
Lemma compressed {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof. move=>Pattern. by rewrite /DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /DUTRawRegisterSource.DUTRawRegisterSource.instruction(low_two op _ Pattern). Qed.
Lemma decoded_class {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=4.
Proof.
 move=>Pattern. have[_[_ Decoded]]:=CBasicImmediateCaptureDecode.CBasicImmediateCaptureDecode.base_fields view op Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation. have Tags:=f_equal to_nat Equation.
 have Bound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite(@to_nat_from_nat_bounded 4 4 Logic.eq_refl)(@to_nat_from_nat_bounded 4 _ Bound)in Tags. exact(Logic.eq_sym Tags).
Qed.
Theorem normal_class {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)=4.
Proof. move=>Pattern Clear. rewrite /DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag /DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class /DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id Clear(decoded_class view op Pattern). reflexivity. Qed.
Theorem normal_source_kinds {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3349%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Pattern Clear. have Class:=normal_class view op Pattern Clear.
 have[Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in Left. unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Right.
 rewrite Class /SourceKindTableSemantics.SourceKindTableSemantics.pc_source /SourceKindTableSemantics.SourceKindTableSemantics.immediate_source in Left,Right.
 rewrite andbF in Left. exact(conj Left Right).
Qed.
Theorem normal_indices {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=match op with CBasicImmediateSelection.CBasicImmediateSelection.CADDI=>extract 11 7(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))|_=>zeros 5 end /\
 Store.acc 3344%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>Pattern Clear. have Class:=normal_class view op Pattern Clear.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Class.
 have Compressed:=compressed view op Pattern. have[Tag1 _]:=NutProof.CBasicImmediateSourceTags.CBasicImmediateSourceTags.actual_tags view op Pattern.
 have[Read1 Read2]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false. have[Select1 Select2]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite Select1 in Read1. rewrite Select2 in Read2. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 in Read1. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 in Read2.
 rewrite PC Compressed Tag1 NutProof.CBasicImmediateSourceTags.CBasicImmediateSourceTags.decoded_left in Read1. rewrite Imm in Read2.
 split.
 - rewrite Read1. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. destruct op;[apply size_extract|apply size_zeros|apply size_zeros].
 - rewrite Read2. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_zeros 5)).
Qed.
Theorem actual_write_port {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Pattern. have Class:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Class. rewrite(decoded_class view op Pattern)in Class.
 change(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then 4 else 0))in Class.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have Node:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num 49965%num 2 2 Node.
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Value Class.
 case:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem complete_decoder_controls {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 7 64 else from_nat 7 0) /\
 Store.acc 49909%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 0 else from_nat 3 3).
Proof.
 move=>Pattern. have[Function[FU _]]:=CBasicImmediateCaptureDecode.CBasicImmediateCaptureDecode.base_fields view op Pattern.
 exact(CaptureFunction64Fault.CaptureFunction64Fault.complete_fields view(conj Function FU)).
Qed.
End CBasicImmediateRawSourceFields.
