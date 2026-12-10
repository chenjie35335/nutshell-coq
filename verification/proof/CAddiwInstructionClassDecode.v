From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require RVCInstructionPatterns.
Module CAddiwInstructionClassDecode.
Module R:=RVCInstructionPatterns.RVCInstructionPatterns.
Definition mask:=R.mask(R.at_pattern 7).
Definition literal:=R.literal(R.at_pattern 7).
Definition pattern word:=literal==low 64(andB word mask).
Lemma mask_size:size mask = 64.
Proof. reflexivity. Qed.
Lemma class_pattern word:R.class_guard 7 word ->pattern word.
Proof. move=>/andP[Match _]. exact Match. Qed.
End CAddiwInstructionClassDecode.
