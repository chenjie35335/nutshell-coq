From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require RVCInstructionPatterns.
Module CAddiwInstructionClassDecode.

Definition mask:=NutProof.RVCInstructionPatterns.RVCInstructionPatterns.mask(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 7).
Definition literal:=NutProof.RVCInstructionPatterns.RVCInstructionPatterns.literal(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 7).
Definition pattern word:=literal==low 64(andB word mask).
Lemma mask_size:size mask = 64.
Proof. reflexivity. Qed.
Lemma class_pattern word:NutProof.RVCInstructionPatterns.RVCInstructionPatterns.class_guard 7 word ->pattern word.
Proof. move=>/andP[Match _]. exact Match. Qed.
End CAddiwInstructionClassDecode.
