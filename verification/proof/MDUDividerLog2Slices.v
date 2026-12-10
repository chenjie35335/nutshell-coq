From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require MDUDividerLog2Math.
Module MDUDividerLog2Slices.
Module M:=MDUDividerLog2Math.MDUDividerLog2Math.
Lemma width_positive depth:0<M.width depth.
Proof. have W:=M.width_positive depth. apply/ltP. exact W. Qed.
Theorem lower_extract depth word:
 extract(M.width depth-1)0 word=M.lower depth word.
Proof.
 have Pos:=width_positive depth.
 have Bound:M.width depth<=M.width depth+M.width depth by exact(leq_addr _ _).
 have Last:M.width depth-1+1=M.width depth.
 { rewrite subn1 addn1. exact(prednK Pos). }
 unfold extract,M.lower,M.normalized. cbn[M.width].
 change(high(M.width depth-1-0+1)(low(M.width depth-1+1)word)=low(M.width depth)(low(M.width depth+M.width depth)word)).
 rewrite subn0 Last(low_low _ Bound).
 have High:=high_size(low(M.width depth)word). by rewrite size_low in High.
Qed.
Theorem upper_extract depth word:
 extract(M.width depth.+1-1)(M.width depth)word=M.upper depth word.
Proof.
 have Pos:=M.width_positive depth.
 have Last:M.width depth.+1-1+1=M.width depth.+1.
 { change(Nat.add(Nat.sub(Nat.add(M.width depth)(M.width depth))1)1=Nat.add(M.width depth)(M.width depth)). lia. }
 have Count:M.width depth.+1-1-M.width depth+1=M.width depth.
 { change(Nat.add(Nat.sub(Nat.sub(Nat.add(M.width depth)(M.width depth))1)(M.width depth))1=M.width depth). lia. }
 unfold extract,M.upper,M.normalized. rewrite Last Count. reflexivity.
Qed.
Print Assumptions lower_extract.
Print Assumptions upper_extract.
End MDUDividerLog2Slices.
