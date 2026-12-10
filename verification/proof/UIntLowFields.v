From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require UIntLowMask.
Module UIntLowFields.
Lemma extract_low32 hi lo word : hi < 32 ->
 extract hi lo (low 32 word)=extract hi lo word.
Proof.
 move=>Bound. have Bound':hi+1<=32 by rewrite addn1.
 by rewrite /extract (low_low _ Bound').
Qed.
Lemma padded_mask_low32 width mask word : width<=32 -> size mask=width ->
 low 64 (andB word (zext (64-width) mask))=
 zext (64-width) (andB (low width (low 32 word)) mask).
Proof.
 move=>Bound Size.
 have Wide:width<=64. { apply (leq_trans Bound). reflexivity. }
 have Project:=UIntLowMask.UIntLowMask.padded_mask_low (64-width) mask word.
 rewrite Size (subnKC Wide) in Project.
 by rewrite Project (low_low _ Bound).
Qed.
Print Assumptions extract_low32.
Print Assumptions padded_mask_low32.
End UIntLowFields.
