From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require RVCInstructionPatterns.
Module CSLLIInstructionClassDecode.

Definition mask:=NutProof.RVCInstructionPatterns.RVCInstructionPatterns.mask(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 23).
Definition literal:=NutProof.RVCInstructionPatterns.RVCInstructionPatterns.literal(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 23).
Definition pattern word:=literal==low 64(andB word mask).
Lemma mask_size:size mask = 64.
Proof. reflexivity. Qed.
Lemma class_pattern word:NutProof.RVCInstructionPatterns.RVCInstructionPatterns.class_guard 23 word ->pattern word.
Proof. move=>/andP[Match _]. exact Match. Qed.
End CSLLIInstructionClassDecode.
