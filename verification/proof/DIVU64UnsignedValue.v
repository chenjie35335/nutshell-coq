From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require ReferenceDIVUActualArithmetic.
Module DIVU64UnsignedValue.
Module R:=ReferenceDIVUActualArithmetic.ReferenceDIVUActualArithmetic.
Theorem calculate_width left right:size(R.calculate left right)= 64.
Proof.
 unfold R.calculate. case:(low 64 right==zeros 64);[exact(size_ones 64)|exact(size_low 64 _)].
Qed.
Theorem calculate_value left right:(0<to_Zpos(low 64 right))%Z ->
 to_Zpos(R.calculate left right)=(to_Zpos(low 64 left)/to_Zpos(low 64 right))%Z.
Proof.
 move=>Positive.
 have Clear:(low 64 right==zeros 64)=false.
 { case E:(low 64 right==zeros 64);last reflexivity.
   have Zero:low 64 right=zeros 64 by apply/eqP;exact E.
   rewrite Zero to_Zpos_zeros in Positive. lia. }
 have Nonzero:~~(low 64 right==zeros(size(low 64 right)))by rewrite size_low Clear.
 have Same:size(low 64 right)=size(low 64 left)by rewrite !size_low.
 have Division:=@to_Zpos_udivB'(low 64 left)(low 64 right)Same Nonzero.
 unfold R.calculate. rewrite Clear -to_Zpos_mod_pow2 Division.
 apply Z.mod_small.
 have Nonnegative:=@to_Zpos_ge0(low 64 left).
 have Bound:=to_Zpos_bounded(low 64 left). rewrite size_low in Bound.
 split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[exact Positive|nia]].
Qed.
Print Assumptions calculate_width.
Print Assumptions calculate_value.
End DIVU64UnsignedValue.
