From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require ReferenceDIVOverflowCompatibility.
Module SignedQuotientMagnitudeAgreement.
Theorem magnitude_quotient word left right:
 size word=64 ->
 to_Zpos word=(if Z.eqb(to_Zpos(absB(low 64 right)))0 then (2^64-1)%Z
 else(to_Zpos(absB(low 64 left))/to_Zpos(absB(low 64 right)))%Z) ->
 word=udivB'(absB(low 64 left))(absB(low 64 right)).
Proof.
 move=>Width Value.
 have LW:size(absB(low 64 left))=64 by rewrite size_absB size_low.
 have RW:size(absB(low 64 right))=64 by rewrite size_absB size_low.
 apply to_Zpos_inj_ss;first by rewrite /udivB' size_udivB Width LW.
 case Zero:(absB(low 64 right)==zeros 64).
 - have Right:absB(low 64 right)=zeros 64 by apply/eqP;exact Zero.
   rewrite Right to_Zpos_zeros Z.eqb_refl in Value.
   rewrite Right /udivB' udivB0 /= LW to_Zpos_ones.
   exact Value.
 - have Nonzero:~~(absB(low 64 right)==zeros(size(absB(low 64 right))))by rewrite RW Zero.
   have Positive:=neq_zeros_to_Zpos_gt0 Nonzero.
   have Clear:Z.eqb(to_Zpos(absB(low 64 right)))0=false by apply Z.eqb_neq;lia.
   rewrite Clear in Value.
   have Same:size(absB(low 64 right))=size(absB(low 64 left))by rewrite RW LW.
   rewrite(@to_Zpos_udivB'(absB(low 64 left))(absB(low 64 right))Same Nonzero).
   exact Value.
Qed.
Theorem signed_quotient word left right:
 size word=64 ->
 to_Zpos word=(if Z.eqb(to_Zpos(absB(low 64 right)))0 then (2^64-1)%Z
 else(to_Zpos(absB(low 64 left))/to_Zpos(absB(low 64 right)))%Z) ->
 (if low 64 right==zeros 64 then word
 else if msb(low 64 left)==msb(low 64 right)then word else negB word)=
 ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.isa_calculate left right.
Proof.
 move=>Width Value.
 rewrite(magnitude_quotient word left right Width Value).
 unfold ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.isa_calculate.
 case Zero:(low 64 right==zeros 64).
 - have Right:low 64 right=zeros 64 by apply/eqP;exact Zero.
   by rewrite Right absB_zeros /udivB' udivB0 /= size_absB size_low.
 - have SW:size(sdivB(low 64 left)(low 64 right))=64 by rewrite size_sdivB size_low.
   have Keep:=low_size(sdivB(low 64 left)(low 64 right)). rewrite SW in Keep.
   by rewrite Keep /sdivB /udivB'.
Qed.
Print Assumptions magnitude_quotient.
Print Assumptions signed_quotient.
End SignedQuotientMagnitudeAgreement.
