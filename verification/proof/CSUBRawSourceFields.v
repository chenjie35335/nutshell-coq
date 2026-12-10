From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSUBInstructionClassDecode CSRRegisterSourceKindWord SUBFunctionFaultClear DUTRVCBitwiseReadIndices DUTRVCPatternInterpretation DUTRawSourceKinds DUTRawRegisterSource DUTDecodedInstructionSources DUTDestinationControlBindings DUTBitwiseDestinationPorts.
Module CSUBRawSourceFields.
Module D:=CSUBInstructionClassDecode.CSUBInstructionClassDecode.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module S:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.
Lemma pattern_fit word:D.pattern(LoCircuit.LoCircuit.fit(Fuint 64)word)<->D.pattern word.
Proof. unfold D.pattern. rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (leqnn 64)). reflexivity. Qed.
Lemma low_two word:D.pattern word ->low 2 word=[::true;false].
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:2<=64))(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word D.mask Logic.eq_refl)in Low.
 change([::true;false]=low 2 word)in Low. exact(Logic.eq_sym Low).
Qed.
Lemma compressed {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->R.is_compressed false(L.lane_store view)=true.
Proof.
 move=>Pattern. rewrite /R.is_compressed /R.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /R.instruction(low_two _ Pattern). reflexivity.
Qed.
Lemma rvc_guard word:D.pattern word ->RVCInstructionPatterns.RVCInstructionPatterns.class_guard 14 word.
Proof.
 have Mask:RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 14)=D.mask by vm_compute.
 have Literal:RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 14)=D.literal by vm_compute.
 have Exclusion:forall w,RVCInstructionPatterns.RVCInstructionPatterns.exclusion 14 w=true by move=>w;reflexivity.
 move=>Pattern. unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard,RVCInstructionPatterns.RVCInstructionPatterns.matches.
 by rewrite Exclusion andbT Mask Literal.
Qed.
Lemma actual_tags {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->S.rvc_tag false false(L.lane_store view)=6 /\S.rvc_tag false true(L.lane_store view)=7.
Proof.
 move=>Pattern. have Guard:=rvc_guard _ Pattern.
 unfold S.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,R.instruction.
 rewrite(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag 14 _ false Logic.eq_refl Guard)(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag 14 _ true Logic.eq_refl Guard).
 split;reflexivity.
Qed.
Theorem normal_indices {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(L.lane_store view)) ->
 is_zero(Store.acc 50659%num(L.lane_store view))=true ->
 Store.acc 3345%num(L.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(R.instruction_word false(L.lane_store view))9 7 /\
 Store.acc 3344%num(L.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(R.instruction_word false(L.lane_store view))4 2.
Proof.
 move=>Pattern Clear.
 have Class:=D.actual_class view false Pattern Clear.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(S.class_tag false(L.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(S.class_tag false(L.lane_store view))=false by rewrite Class.
 have Compressed:=compressed view Pattern. have[Tag1 Tag2]:=actual_tags view Pattern.
 have[Read1 Read2]:=R.actual_read_contract view false.
 have[Select1 Select2]:=S.actual_selection view false.
 rewrite Select1 in Read1. rewrite Select2 in Read2.
 unfold S.selected1 in Read1. unfold S.selected2 in Read2.
 rewrite PC Compressed Tag1 in Read1. rewrite Imm Compressed Tag2 in Read2.
 split.
 - rewrite Read1. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
   unfold DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded,RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.selected,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime.
   by rewrite size_cat size_from_nat.
 - rewrite Read2. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
   unfold DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded,RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.selected,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime.
   by rewrite size_cat size_from_nat.
Qed.
End CSUBRawSourceFields.
