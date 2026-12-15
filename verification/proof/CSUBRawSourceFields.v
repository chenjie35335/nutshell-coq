From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSUBInstructionClassDecode CSRRegisterSourceKindWord SUBFunctionFaultClear DUTRVCBitwiseReadIndices DUTRVCPatternInterpretation DUTRawSourceKinds DUTRawRegisterSource DUTDecodedInstructionSources DUTDestinationControlBindings DUTBitwiseDestinationPorts.
Module CSUBRawSourceFields.





Lemma pattern_fit word:NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern(LoCircuit.LoCircuit.fit(Fuint 64)word)<->NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern word.
Proof. unfold NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern. rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (leqnn 64)). reflexivity. Qed.
Lemma low_two word:NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern word ->low 2 word=[::true;false].
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:2<=64))(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.mask Logic.eq_refl)in Low.
 change([::true;false]=low 2 word)in Low. exact(Logic.eq_sym Low).
Qed.
Lemma compressed {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof.
 move=>Pattern. rewrite /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction(low_two _ Pattern). reflexivity.
Qed.
Lemma rvc_guard word:NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern word ->RVCInstructionPatterns.RVCInstructionPatterns.class_guard 14 word.
Proof.
 have Mask:RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 14)=NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.mask by vm_compute.
 have Literal:RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 14)=NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.literal by vm_compute.
 have Exclusion:forall w,RVCInstructionPatterns.RVCInstructionPatterns.exclusion 14 w=true by move=>w;reflexivity.
 move=>Pattern. unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard,RVCInstructionPatterns.RVCInstructionPatterns.matches.
 by rewrite Exclusion andbT Mask Literal.
Qed.
Lemma actual_tags {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=6 /\NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=7.
Proof.
 move=>Pattern. have Guard:=rvc_guard _ Pattern.
 unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag 14 _ false Logic.eq_refl Guard)(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag 14 _ true Logic.eq_refl Guard).
 split;reflexivity.
Qed.
Theorem normal_indices {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))9 7 /\
 Store.acc 3344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))4 2.
Proof.
 move=>Pattern Clear.
 have Class:=NutProof.CSUBInstructionClassDecode.CSUBInstructionClassDecode.actual_class view false Pattern Clear.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Compressed:=compressed view Pattern. have[Tag1 Tag2]:=actual_tags view Pattern.
 have[Read1 Read2]:=NutProof.DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false.
 have[Select1 Select2]:=NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite Select1 in Read1. rewrite Select2 in Read2.
 unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 in Read1. unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 in Read2.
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
