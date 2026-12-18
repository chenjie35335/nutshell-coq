From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutFixed Require RFPortJointDivLog2Math.
Module RFPortJointDivLog2Slices.

Lemma width_positive depth:0<NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.
Proof. have W:=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width_positive depth. apply/ltP. exact W. Qed.
Theorem lower_extract depth word:
 extract(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth-1)0 word=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.lower depth word.
Proof.
 have Pos:=width_positive depth.
 have Bound:NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth<=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth+NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth by exact(leq_addr _ _).
 have Last:NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth-1+1=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.
 { rewrite subn1 addn1. exact(prednK Pos). }
 unfold extract,NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.lower,NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.normalized. cbn[NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width].
 change(high(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth-1-0+1)(low(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth-1+1)word)=low(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth)(low(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth+NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth)word)).
 rewrite subn0 Last(low_low _ Bound).
 have High:=high_size(low(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth)word). by rewrite size_low in High.
Qed.
Theorem upper_extract depth word:
 extract(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.+1-1)(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth)word=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper depth word.
Proof.
 have Pos:=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width_positive depth.
 have Last:NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.+1-1+1=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.+1.
 { change(Nat.add(Nat.sub(Nat.add(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth)(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth))1)1=Nat.add(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth)(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth)). lia. }
 have Count:NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.+1-1-NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth+1=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth.
 { change(Nat.add(Nat.sub(Nat.sub(Nat.add(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth)(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth))1)(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth))1=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth). lia. }
 unfold extract,NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper,NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.normalized. rewrite Last Count. reflexivity.
Qed.
Print Assumptions lower_extract.
Print Assumptions upper_extract.
End RFPortJointDivLog2Slices.
