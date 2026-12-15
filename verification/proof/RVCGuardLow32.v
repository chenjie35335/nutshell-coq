From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require RVCFamilyGuards RVCInstructionPatterns DUTBitwiseFunctionSelection DecoderMaskProjection ReferenceRFStandardSourceLeaves.
Module RVCGuardLow32.
Lemma matches_low32 f word:RVCInstructionPatterns.RVCInstructionPatterns.matches(RVCFamilyGuards.RVCFamilyGuards.row f)(low 32 word)= RVCInstructionPatterns.RVCInstructionPatterns.matches(RVCFamilyGuards.RVCFamilyGuards.row f)word.
Proof.
 have Mask:RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row f))=zext 32(low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row f))))by destruct f;reflexivity.
 set mask:=low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row f))).
 have Width:size mask= 32 by rewrite /mask size_low.
 have Keep:low 64(zext 32 mask)=zext 32 mask.
 { have Size:size(zext 32 mask)=64 by rewrite size_zext Width. by rewrite -{1}Size low_size. }
 unfold RVCInstructionPatterns.RVCInstructionPatterns.matches. rewrite Mask.
 change ((RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row f))==low 64(andB(low 32 word)(zext 32 mask)))=(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row f))==low 64(andB word(zext 32 mask)))).
 rewrite !DecoderMaskProjection.DecoderMaskProjection.low_andB Keep
 !(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ Width)
 (low_low _ (leqnn 32)). reflexivity.
Qed.
Lemma legal_low32 f word:RVCFamilyGuards.RVCFamilyGuards.legal_fields f(low 32 word)= RVCFamilyGuards.RVCFamilyGuards.legal_fields f word.
Proof.
 destruct f;unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm;
 rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true))
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true))
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true))
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true));reflexivity.
Qed.
Theorem guard_low32 f word:RVCFamilyGuards.RVCFamilyGuards.guard f(low 32 word)= RVCFamilyGuards.RVCFamilyGuards.guard f word.
Proof. by rewrite/RVCFamilyGuards.RVCFamilyGuards.guard matches_low32 legal_low32. Qed.
End RVCGuardLow32.
