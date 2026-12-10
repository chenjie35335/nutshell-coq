From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require Import RVCInstructionPatterns.
Module RVCDecodeBounds.
Lemma fold_bound right word rows bound :
 all (fun row=>RVCInstructionPatterns.RVCInstructionPatterns.tag right row<bound) rows -> 0<bound ->
 foldr (fun row rest=>if RVCInstructionPatterns.RVCInstructionPatterns.matches row word then RVCInstructionPatterns.RVCInstructionPatterns.tag right row else rest) 0 rows<bound.
Proof.
 elim:rows=>[|row rows IH]; first by move=> _.
 move=> /andP[Head Tail] Positive. simpl.
 destruct (RVCInstructionPatterns.RVCInstructionPatterns.matches row word); [exact Head|exact (IH Tail Positive)].
Qed.
Theorem decode_bound right word :
 RVCInstructionPatterns.RVCInstructionPatterns.decode right word<2^(if right then 3 else 4).
Proof.
 unfold RVCInstructionPatterns.RVCInstructionPatterns.decode. apply fold_bound.
 - destruct right; vm_compute; reflexivity.
 - destruct right; reflexivity.
Qed.
Print Assumptions decode_bound.
End RVCDecodeBounds.
