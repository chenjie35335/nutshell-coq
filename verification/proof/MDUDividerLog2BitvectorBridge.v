From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require MDUDividerLog2Math.
Module MDUDividerLog2BitvectorBridge.
Module M:=MDUDividerLog2Math.MDUDividerLog2Math.
Definition encode4 word:=
 if is_zero(extract 3 3 word)then
   if is_zero(extract 2 2 word)then zext 1(extract 1 1 word)
   else from_nat 2 2
 else from_nat 2 3.
Lemma encode4_low word:encode4(low 4 word)=encode4 word.
Proof.
 unfold encode4,extract. rewrite !(low_low _ (Logic.eq_refl true:4<=4))
 !(low_low _ (Logic.eq_refl true:3<=4)) !(low_low _ (Logic.eq_refl true:2<=4)). reflexivity.
Qed.
Lemma index2_low word:M.index 2(low 4 word)=M.index 2 word.
Proof.
 change((if is_zero(M.upper 1(low 4 word))then M.index 1(M.lower 1(low 4 word))else 2+M.index 1(M.upper 1(low 4 word)))%Z=M.index 2 word).
 unfold M.upper,M.lower,M.normalized. change(low(M.width 2)(low 4 word))with(low 4(low 4 word)).
 rewrite(low_low _ (Logic.eq_refl true:4<=4)). reflexivity.
Qed.
Lemma encode4_sized word:size word= 4 ->to_Zpos(encode4 word)=M.index 2 word.
Proof.
 case:word=>[|b0[|b1[|b2[|b3[|b4 tail]]]]];move=>Size;try discriminate Size.
 repeat match goal with b:bool|-_=>destruct b end;vm_compute;reflexivity.
Qed.
Theorem encode4_index word:to_Zpos(encode4 word)=M.index 2 word.
Proof.
 rewrite -(encode4_low word) -(index2_low word). apply encode4_sized. exact(size_low 4 word).
Qed.
Theorem encode4_width word:size(encode4 word)= 2.
Proof.
 unfold encode4. destruct(is_zero(extract 3 3 word));last exact(size_from_nat 2 3).
 destruct(is_zero(extract 2 2 word));last exact(size_from_nat 2 2).
 by rewrite size_zext size_extract.
Qed.
Print Assumptions encode4_index.
Print Assumptions encode4_width.
End MDUDividerLog2BitvectorBridge.
