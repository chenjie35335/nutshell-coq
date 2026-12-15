From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require REMU64UnsignedValue.
Module SignedRemainderMagnitudeAgreement.

Lemma unsigned_remainder left right:
 NutProof.ReferenceREMUActualArithmetic.ReferenceREMUActualArithmetic.calculate left right=uremB(low 64 left)(low 64 right).
Proof.
 unfold NutProof.ReferenceREMUActualArithmetic.ReferenceREMUActualArithmetic.calculate. case Zero:(low 64 right==zeros 64).
 - have Word:low 64 right=zeros 64 by apply/eqP;exact Zero.
   by rewrite Word /uremB udivB0.
 - have Width:size(uremB(low 64 left)(low 64 right))=64 by rewrite size_uremB size_low.
   by rewrite -{1}Width low_size.
Qed.
Theorem magnitude_remainder word left right:
 size word=64 ->
 to_Zpos word=(if Z.eqb(to_Zpos(absB(low 64 right)))0 then to_Zpos(absB(low 64 left))
 else to_Zpos(absB(low 64 left))mod to_Zpos(absB(low 64 right)))%Z ->
 word=uremB(absB(low 64 left))(absB(low 64 right)).
Proof.
 move=>Width Value.
 have LW:size(absB(low 64 left))=64 by rewrite size_absB size_low.
 have RW:size(absB(low 64 right))=64 by rewrite size_absB size_low.
 have LL:low 64(absB(low 64 left))=absB(low 64 left)by rewrite -{1}LW low_size.
 have RL:low 64(absB(low 64 right))=absB(low 64 right)by rewrite -{1}RW low_size.
 have Calculate:=REMU64UnsignedValue.REMU64UnsignedValue.calculate_value(absB(low 64 left))(absB(low 64 right)).
 rewrite unsigned_remainder LL RL in Calculate.
 apply to_Zpos_inj_ss;first by rewrite Width size_uremB LW.
 by rewrite Value Calculate.
Qed.
Theorem signed_remainder word left right:
 size word=64 ->
 to_Zpos word=(if Z.eqb(to_Zpos(absB(low 64 right)))0 then to_Zpos(absB(low 64 left))
 else to_Zpos(absB(low 64 left))mod to_Zpos(absB(low 64 right)))%Z ->
 (if msb(low 64 left)then negB word else word)=sremB(low 64 left)(low 64 right).
Proof.
 move=>Width Value. rewrite(magnitude_remainder word left right Width Value).
 reflexivity.
Qed.
Print Assumptions unsigned_remainder.
Print Assumptions magnitude_remainder.
Print Assumptions signed_remainder.
End SignedRemainderMagnitudeAgreement.
