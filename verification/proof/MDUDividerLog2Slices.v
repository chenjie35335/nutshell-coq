From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require MDUDividerLog2Math.
Module MDUDividerLog2Slices.

Lemma width_positive depth:0<NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.
Proof. have W:=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width_positive depth. apply/ltP. exact W. Qed.
Theorem lower_extract depth word:
 extract(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth-1)0 word=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower depth word.
Proof.
 have Pos:=width_positive depth.
 have Bound:NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth<=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth+NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth by exact(leq_addr _ _).
 have Last:NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth-1+1=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.
 { rewrite subn1 addn1. exact(prednK Pos). }
 unfold extract,NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower,NutProof.MDUDividerLog2Math.MDUDividerLog2Math.normalized. cbn[NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width].
 change(high(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth-1-0+1)(low(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth-1+1)word)=low(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)(low(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth+NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)word)).
 rewrite subn0 Last(low_low _ Bound).
 have High:=high_size(low(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)word). by rewrite size_low in High.
Qed.
Theorem upper_extract depth word:
 extract(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.+1-1)(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)word=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word.
Proof.
 have Pos:=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width_positive depth.
 have Last:NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.+1-1+1=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.+1.
 { change(Nat.add(Nat.sub(Nat.add(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth))1)1=Nat.add(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)). lia. }
 have Count:NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.+1-1-NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth+1=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth.
 { change(Nat.add(Nat.sub(Nat.sub(Nat.add(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth))1)(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth))1=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth). lia. }
 unfold extract,NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper,NutProof.MDUDividerLog2Math.MDUDividerLog2Math.normalized. rewrite Last Count. reflexivity.
Qed.
Print Assumptions lower_extract.
Print Assumptions upper_extract.
End MDUDividerLog2Slices.
