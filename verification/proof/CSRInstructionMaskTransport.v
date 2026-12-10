From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require CSRRegisterSourceKindDecode CSRDelegationReservedBitsMath MstatusBitProjection MscratchInstructionFields DecoderMaskProjection.
Module CSRInstructionMaskTransport.
Lemma mask_above32 index : 32<=index -> nth false CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask index=false.
Proof.
 move=> Bound.
 have Split:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask=from_nat 32 28799++zeros 32 by vm_compute;reflexivity.
 have Outside:(index<32)=false by rewrite ltnNge Bound.
 rewrite Split nth_cat size_from_nat Outside /zeros nth_nseq. by case:(index-32<32).
Qed.
Lemma masked_low32 word :
 low 64 (andB (low 32 word) CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask)=
 low 64 (andB word CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask).
Proof.
 apply (@eq_from_nth _ false);first by rewrite !size_low.
 move=> index. rewrite size_low=> Bound.
 rewrite !MstatusBitProjection.MstatusBitProjection.nth_low_inside // !CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.nth_and.
 case Small:(index<32).
 - by rewrite MstatusBitProjection.MstatusBitProjection.nth_low_inside.
 - have Large:32<=index by rewrite leqNgt Small.
   by rewrite (mask_above32 index Large) !andbF.
Qed.
Lemma checker_pattern op word :
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (MscratchInstructionFields.MscratchInstructionFields.checker_expression word) <->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op word.
Proof.
 unfold CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low masked_low32.
 rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _ (leqnn 64)). reflexivity.
Qed.
Print Assumptions checker_pattern.
End CSRInstructionMaskTransport.
