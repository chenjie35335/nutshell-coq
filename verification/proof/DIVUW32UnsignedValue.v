From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require ReferenceDIVUWActualArithmetic.
Module DIVUW32UnsignedValue.

Theorem calculate_width left right:size(NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.core left right)= 32.
Proof.
 unfold NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.core. case:(low 32 right==zeros 32);[exact(size_ones 32)|exact(size_low 32 _)].
Qed.
Theorem calculate_value left right:(0<to_Zpos(low 32 right))%Z ->
 to_Zpos(NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.core left right)=(to_Zpos(low 32 left)/to_Zpos(low 32 right))%Z.
Proof.
 move=>Positive.
 have Clear:(low 32 right==zeros 32)=false.
 { case E:(low 32 right==zeros 32);last reflexivity.
   have Zero:low 32 right=zeros 32 by apply/eqP;exact E.
   rewrite Zero to_Zpos_zeros in Positive. lia. }
 have Nonzero:~~(low 32 right==zeros(size(low 32 right)))by rewrite size_low Clear.
 have Same:size(low 32 right)=size(low 32 left)by rewrite !size_low.
 have Division:=@to_Zpos_udivB'(low 32 left)(low 32 right)Same Nonzero.
 unfold NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.core. rewrite Clear -to_Zpos_mod_pow2 Division.
 apply Z.mod_small.
 have Nonnegative:=@to_Zpos_ge0(low 32 left).
 have Bound:=to_Zpos_bounded(low 32 left). rewrite size_low in Bound.
 split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[exact Positive|nia]].
Qed.
Theorem total_value left right:
 to_Zpos(NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.core left right)=
 if Z.eqb(to_Zpos(low 32 right))0 then (2^32-1)%Z
 else(to_Zpos(low 32 left)/to_Zpos(low 32 right))%Z.
Proof.
 case Zero:(low 32 right==zeros 32).
 - have Word:low 32 right=zeros 32 by apply/eqP;exact Zero.
   have Value:to_Zpos(low 32 right)=0%Z by rewrite Word to_Zpos_zeros.
   unfold NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.core. rewrite Zero Value Z.eqb_refl to_Zpos_ones. reflexivity.
 - have Nonzero:~~(low 32 right==zeros(size(low 32 right)))by rewrite size_low Zero.
   have Positive:=neq_zeros_to_Zpos_gt0 Nonzero.
   have Clear:(Z.eqb(to_Zpos(low 32 right))0)=false by apply Z.eqb_neq;lia.
   by rewrite Clear(calculate_value _ _ Positive).
Qed.
Print Assumptions total_value.
Print Assumptions calculate_width.
Print Assumptions calculate_value.
End DIVUW32UnsignedValue.
