From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTRVCImmediateInterpretation DUTCAndiImmediate ReferenceDUTBitwiseFunction CControlImmediateLookup.
Module CControlImmediateSelection.




Inductive operation:=CJ|CBEQZ|CBNEZ.
Definition row op:=match op with CJ=>20|CBEQZ=>21|CBNEZ=>22 end.
Definition tag op:=match op with CJ=>8|CBEQZ=>9|CBNEZ=>9 end.
Definition pattern op word:=RVCInstructionPatterns.RVCInstructionPatterns.class_guard(row op)word.
Lemma row_bound op:row op<33.
Proof. destruct op;reflexivity. Qed.
Lemma tag_value op:DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.tag(row op)=tag op.
Proof. destruct op;reflexivity. Qed.
Lemma low_bits op:
 low 2(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)))=ones 2 /\
 low 2(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)))=[::true;false].
Proof. destruct op;split;reflexivity. Qed.
Theorem selected_tag op word:pattern op word ->
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false word=tag op.
Proof.
 move=>Guard. rewrite DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation (DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate _ _ (row_bound op) Guard).
 exact(tag_value op).
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_tag op:
 pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50078%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5(tag op).
Proof.
 move=>Guard. rewrite(DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false).
 by rewrite(selected_tag op _ Guard).
Qed.
Theorem compressed op:
 pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof.
 move=>/andP[Match _]. move/eqP:Match=>Match.
 have[Mask Literal]:=low_bits op.
 have Bits:=DecoderMaskProjection.DecoderMaskProjection.fitted_masked_match_low 2 64 _ _ _ (erefl true) Mask (esym Match).
 rewrite Literal in Bits.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
   (low_low _ (erefl true:2<=64)) in Bits.
 have WordBits:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;false].
 { rewrite -(low_low _ (erefl true:2<=32))(ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low view)(low_low _ (erefl true:2<=32)). exact Bits. }
 unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed.
 have Extract:extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) by symmetry;exact(@low_as_extract 2 _ (erefl true:0<2)).
 by rewrite Extract WordBits.
Qed.
Theorem actual_jump_immediate:
 pattern CJ(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Guard. have Tag:=selected_tag CJ _ Guard. have Plain:=compressed CJ Guard.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false)(CControlImmediateLookup.CControlImmediateLookup.jump_lookup _ Tag Plain). reflexivity.
Qed.
Theorem actual_branch_immediate op:
 (op=CBEQZ \/ op=CBNEZ) ->pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Cases Guard. have Tag:=selected_tag op _ Guard. have Plain:=compressed op Guard.
 have Tag9:DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=9.
 { destruct Cases as[Case|Case];subst op;exact Tag. }
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false)(CControlImmediateLookup.CControlImmediateLookup.branch_lookup _ Tag9 Plain). reflexivity.
Qed.
End Actual.
Print Assumptions actual_jump_immediate.
Print Assumptions actual_branch_immediate.
End CControlImmediateSelection.
