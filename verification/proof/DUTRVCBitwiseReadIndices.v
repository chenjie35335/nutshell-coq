From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTRVCBitwiseClass DUTRawSourceKinds.
From NutProof Require DUTRVCPatternInterpretation DecoderMaskProjection ReferenceDUTRVCBitwiseFunction.
Module DUTRVCBitwiseReadIndices.
Definition immediate (f:ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.family) := false.
Lemma class_flags f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 SourceKindTableSemantics.SourceKindTableSemantics.pc_source(DUTRVCBitwiseClass.DUTRVCBitwiseClass.class_tag f)=false /\
 SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTRVCBitwiseClass.DUTRVCBitwiseClass.class_tag f)=immediate f.
Proof. destruct f;cbn;intros;try discriminate;split;reflexivity. Qed.
Lemma actual_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))then DUTRVCBitwiseClass.DUTRVCBitwiseClass.class_tag f else 0).
Proof.
 intros Ordinary Pattern.
 have Class:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_class_tag view false.
 change(to_nat(Store.acc(49965%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))in Class.
 rewrite (DUTRVCBitwiseClass.DUTRVCBitwiseClass.actual_class view f Ordinary Pattern)in Class.
 have Bound:(if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))then DUTRVCBitwiseClass.DUTRVCBitwiseClass.class_tag f else 0)<16.
 { destruct(is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))),f;reflexivity. }
 rewrite (@to_nat_from_nat_bounded 4 _ Bound)in Class. symmetry. exact Class.
Qed.
Theorem normal_source_kinds {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 SourceKindTableSemantics.SourceKindTableSemantics.pc_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=immediate f /\
 Store.acc(3349%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc(3348%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::immediate f].
Proof.
 intros Ordinary Pattern Normal.
 have Tag:=actual_tag view f Ordinary Pattern. rewrite Normal in Tag.
 have [PC Imm]:=class_flags f Ordinary.
 have [Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in Left.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Right.
 rewrite Tag PC andbF in Left. rewrite Tag Imm in Right.
 split;first by rewrite Tag PC. split;first by rewrite Tag Imm.
 exact(conj Left Right).
Qed.
Definition rvc_row (f:ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.family) := match f with
 ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F6=>15|ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F7=>16|_=>17 end.
Lemma pattern_metadata f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 rvc_row f<33 /\
 RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(rvc_row f))=zext 32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)) /\
 RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(rvc_row f))=zext 32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.literal32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)) /\
 (forall word,RVCInstructionPatterns.RVCInstructionPatterns.exclusion(rvc_row f)word=true) /\
 RVCInstructionPatterns.RVCInstructionPatterns.tag false(rvc_row f)=6 /\
 RVCInstructionPatterns.RVCInstructionPatterns.tag true(rvc_row f)=7.
Proof. destruct f;vm_compute;intro Supported;try discriminate Supported;repeat split;reflexivity. Qed.
Lemma source_pattern_guard {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard(rvc_row f)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Supported Pattern.
 have [Bound[Mask[Literal[Exclusion Tags]]]]:=pattern_metadata f Supported.
 have[Size _]:=proj1(List.Forall_forall _ _)DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.padded_rows _ (DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected_member f Supported).
 unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard,RVCInstructionPatterns.RVCInstructionPatterns.matches.
 rewrite Exclusion andbT Mask Literal. apply/eqP; symmetry.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Keep:low 64(zext 32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)))=zext 32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)).
 { apply DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size. by rewrite size_zext Size. }
 rewrite Keep (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Size).
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (erefl true:32<=64)).
 by rewrite Pattern.
Qed.
Lemma actual_rvc_tags {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(ActualRegisterLane.ActualRegisterLane.lane_store view)=6 /\
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(ActualRegisterLane.ActualRegisterLane.lane_store view)=7.
Proof.
 intros Supported Pattern. have[Bound[_[_[_[Left Right]]]]]:=pattern_metadata f Supported.
 have Guard:=source_pattern_guard view f Supported Pattern.
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite (RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ false Bound Guard) (RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ true Bound Guard) Left Right. split;reflexivity.
Qed.
Lemma low_bits f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 low 2(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f))=ones 2 /\
 low 2(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.literal32(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f))=[::true;false].
Proof. destruct f;vm_compute;intro Supported;try discriminate Supported;split;reflexivity. Qed.
Definition prime_index word hi lo := DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime word hi lo++[::false].
Theorem normal_indices {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7 /\
 Store.acc 3344%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))4 2.
Proof.
 intros Supported Pattern Normal.
 have[Mask Literal]:=low_bits f Supported.
 have Bits:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2 _ _ _ Mask Pattern.
 rewrite(low_low _ (erefl true:2<=32))Literal in Bits.
 have WordBits:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;false].
 { rewrite -(low_low _ (erefl true:2<=32))(ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low view)(low_low _ (erefl true:2<=32)). exact Bits. }
 have Compressed:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed.
   have Extract:extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) by symmetry;exact(@low_as_extract 2 _ (erefl true:0<2)).
   by rewrite Extract WordBits. }
 have[PC[Imm _]]:=normal_source_kinds view f Supported Pattern Normal.
 have[Tag1 Tag2]:=actual_rvc_tags view f Supported Pattern.
 have[Read1 Read2]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false.
 have[Select1 Select2]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite Select1 in Read1. rewrite Select2 in Read2.
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 in Read1.
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 in Read2.
 rewrite PC Compressed Tag1 in Read1. rewrite Imm Compressed Tag2 in Read2.
 split.
 - rewrite Read1. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
   unfold DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded,RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.selected,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime.
   by rewrite size_cat size_from_nat.
 - rewrite Read2. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
   unfold DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded,RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.selected,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime.
   by rewrite size_cat size_from_nat.
Qed.
Print Assumptions actual_rvc_tags.
Print Assumptions normal_indices.
End DUTRVCBitwiseReadIndices.
