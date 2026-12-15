From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CRegisterAddCaptureDecode CSRRegisterSourceKindWord DUTRawSourceKinds DUTDecodedInstructionSources DUTDestinationControlBindings DUTBitwiseDestinationPorts ImmediatePayloadNodeSemantics CaptureFunction64Fault.
Module CRegisterAddRawSourceFields.







Lemma low_two op word:NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op word ->low 2 word=[::false;true].
Proof.
 move=>/andP[Pure _]. change ((NutProof.CRegisterAddCaptureDecode.CRegisterAddCaptureDecode.literal op == low 64 (andB word (NutProof.CRegisterAddCaptureDecode.CRegisterAddCaptureDecode.mask op))) = true) in Pure.
 have Low:=f_equal(low 2)(elimT eqP Pure).
 have Mask:low 2(NutProof.CRegisterAddCaptureDecode.CRegisterAddCaptureDecode.mask op)=ones 2 by destruct op;reflexivity.
 have Literal:low 2(NutProof.CRegisterAddCaptureDecode.CRegisterAddCaptureDecode.literal op)=[::false;true] by destruct op;reflexivity.
 rewrite(low_low _ (Logic.eq_refl true:2<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Literal in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low. exact(Logic.eq_sym Low).
Qed.
Lemma compressed {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof. move=>Pattern. by rewrite /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction(low_two op _ Pattern). Qed.
Lemma decoded_class {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=5.
Proof.
 move=>Pattern. have[_[_ Decoded]]:=NutProof.CRegisterAddCaptureDecode.CRegisterAddCaptureDecode.base_fields view op Pattern.
 have Equation:=NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation. have Tags:=f_equal to_nat Equation.
 have Bound:=NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite(@to_nat_from_nat_bounded 4 5 Logic.eq_refl)(@to_nat_from_nat_bounded 4 _ Bound)in Tags. exact(Logic.eq_sym Tags).
Qed.
Theorem normal_class {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=5.
Proof. move=>Pattern Clear. rewrite /NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag /NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class /NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id Clear(decoded_class view op Pattern). reflexivity. Qed.
Theorem normal_source_kinds {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3349%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3348%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Pattern Clear. have Class:=normal_class view op Pattern Clear.
 have[Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in Left. unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Right.
 rewrite Class /SourceKindTableSemantics.SourceKindTableSemantics.pc_source /SourceKindTableSemantics.SourceKindTableSemantics.immediate_source in Left,Right.
 rewrite andbF in Left. exact(conj Left Right).
Qed.
Theorem normal_indices {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>extract 6 2(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>extract 11 7(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))end /\
 Store.acc 3344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>zeros 5|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>extract 6 2(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))end.
Proof.
 move=>Pattern Clear. have Class:=normal_class view op Pattern Clear.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Compressed:=compressed view op Pattern. have[Tag1 Tag2]:=NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.actual_tags view op Pattern.
 have[Read1 Read2]:=NutProof.DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false. have[Select1 Select2]:=NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite Select1 in Read1. rewrite Select2 in Read2. unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 in Read1. unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 in Read2.
 rewrite PC Compressed Tag1 NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.decoded_left in Read1. rewrite Imm Compressed Tag2 NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.decoded_right in Read2.
 split.
 - rewrite Read1. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. destruct op;apply size_extract.
 - rewrite Read2. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. destruct op;[apply size_zeros|apply size_extract].
Qed.
Theorem actual_write_port {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 3343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Pattern. have Class:=NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 unfold NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Class. rewrite(decoded_class view op Pattern)in Class.
 change(Store.acc 49965%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then 5 else 0))in Class.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have Node:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num 49965%num 2 2 Node.
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Value Class.
 case:(is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem complete_decoder_controls {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 49908%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=(if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 7 64 else from_nat 7 0) /\
 Store.acc 49909%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=(if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 0 else from_nat 3 3).
Proof.
 move=>Pattern. have[Function[FU _]]:=NutProof.CRegisterAddCaptureDecode.CRegisterAddCaptureDecode.base_fields view op Pattern.
 exact(CaptureFunction64Fault.CaptureFunction64Fault.complete_fields view(conj Function FU)).
Qed.
End CRegisterAddRawSourceFields.
