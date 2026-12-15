From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTRVCImmediateInterpretation DUTCAndiImmediate ReferenceDUTBitwiseFunction.
Module CBasicImmediateSelection.




Inductive operation:=CADDI|CLI|CLUI.
Definition row op:=match op with CADDI=>6|CLI=>8|CLUI=>10 end.
Definition tag op:=match op with CADDI=>12|CLI=>10|CLUI=>11 end.
Definition pattern op word:=NutProof.RVCInstructionPatterns.RVCInstructionPatterns.class_guard(row op)word.
Lemma row_bound op:row op<33.
Proof. destruct op;reflexivity. Qed.
Lemma tag_value op:NutProof.DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.tag(row op)=tag op.
Proof. destruct op;reflexivity. Qed.
Lemma low_bits op:
 low 2(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.mask(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)))=ones 2 /\
 low 2(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.literal(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)))=[::true;false].
Proof. destruct op;split;reflexivity. Qed.
Theorem selected_tag op word:pattern op word ->
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false word=tag op.
Proof.
 move=>Guard. rewrite NutProof.DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation (NutProof.DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate _ _ (row_bound op) Guard).
 exact(tag_value op).
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_tag op:
 pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50078%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5(tag op).
Proof.
 move=>Guard. rewrite(DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false).
 by rewrite(selected_tag op _ Guard).
Qed.
Theorem compressed op:
 pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof.
 move=>/andP[Match _]. move/eqP:Match=>Match.
 have[Mask Literal]:=low_bits op.
 have Bits:=DecoderMaskProjection.DecoderMaskProjection.fitted_masked_match_low 2 64 _ _ _ (erefl true) Mask (esym Match).
 rewrite Literal in Bits.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
   (low_low _ (erefl true:2<=64)) in Bits.
 have WordBits:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;false].
 { rewrite -(low_low _ (erefl true:2<=32))(ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low view)(low_low _ (erefl true:2<=32)). exact Bits. }
 unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed.
 have Extract:extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by symmetry;exact(@low_as_extract 2 _ (erefl true:0<2)).
 by rewrite Extract WordBits.
Qed.
Theorem actual_cli_immediate:
 pattern CLI(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3333%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 sext 58(cat(extract 6 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(extract 12 12(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 move=>Guard. have Tag:=selected_tag CLI _ Guard. have Plain:=compressed CLI Guard.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false)(DUTCAndiImmediate.DUTCAndiImmediate.selected_lookup _ Tag Plain). reflexivity.
Qed.
End Actual.
End CBasicImmediateSelection.
