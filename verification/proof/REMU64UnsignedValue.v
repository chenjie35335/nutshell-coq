From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require ReferenceREMUActualArithmetic.
Module REMU64UnsignedValue.

Theorem calculate_width left right:size(NutProof.ReferenceREMUActualArithmetic.ReferenceREMUActualArithmetic.calculate left right)= 64.
Proof. unfold NutProof.ReferenceREMUActualArithmetic.ReferenceREMUActualArithmetic.calculate. case:(low 64 right==zeros 64);exact(size_low 64 _). Qed.
Theorem calculate_nonzero_value left right:(0<to_Zpos(low 64 right))%Z ->
 to_Zpos(NutProof.ReferenceREMUActualArithmetic.ReferenceREMUActualArithmetic.calculate left right)=(to_Zpos(low 64 left)mod to_Zpos(low 64 right))%Z.
Proof.
 move=>Positive.
 have Clear:(low 64 right==zeros 64)=false.
 { case E:(low 64 right==zeros 64);last reflexivity.
   have Zero:low 64 right=zeros 64 by apply/eqP;exact E.
   rewrite Zero to_Zpos_zeros in Positive. lia. }
 have Nonzero:~~(low 64 right==zeros(size(low 64 right)))by rewrite size_low Clear.
 have Same:size(low 64 right)=size(low 64 left)by rewrite !size_low.
 have Modulo:=@to_Zpos_uremB'(low 64 left)(low 64 right)Same Nonzero.
 unfold NutProof.ReferenceREMUActualArithmetic.ReferenceREMUActualArithmetic.calculate. rewrite Clear -to_Zpos_mod_pow2 Modulo.
 apply Z.mod_small.
 have Bounds:=Z.mod_pos_bound(to_Zpos(low 64 left))(to_Zpos(low 64 right))Positive.
 have DivisorBound:=to_Zpos_bounded(low 64 right). rewrite size_low in DivisorBound. lia.
Qed.
Theorem calculate_value left right:
 to_Zpos(NutProof.ReferenceREMUActualArithmetic.ReferenceREMUActualArithmetic.calculate left right)=
 if Z.eqb(to_Zpos(low 64 right))0 then to_Zpos(low 64 left)
 else(to_Zpos(low 64 left)mod to_Zpos(low 64 right))%Z.
Proof.
 case Zero:(low 64 right==zeros 64).
 - have Word:low 64 right=zeros 64 by apply/eqP;exact Zero.
   have Value:to_Zpos(low 64 right)=0%Z by rewrite Word to_Zpos_zeros.
   unfold NutProof.ReferenceREMUActualArithmetic.ReferenceREMUActualArithmetic.calculate. by rewrite Zero Value Z.eqb_refl.
 - have Nonzero:~~(low 64 right==zeros(size(low 64 right)))by rewrite size_low Zero.
   have Positive:=neq_zeros_to_Zpos_gt0 Nonzero.
   have Clear:(Z.eqb(to_Zpos(low 64 right))0)=false by apply Z.eqb_neq;lia.
   by rewrite Clear(calculate_nonzero_value _ _ Positive).
Qed.
Print Assumptions calculate_width.
Print Assumptions calculate_nonzero_value.
Print Assumptions calculate_value.
End REMU64UnsignedValue.
