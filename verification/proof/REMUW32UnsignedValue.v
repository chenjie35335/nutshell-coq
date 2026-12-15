From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require ReferenceREMUWActualArithmetic.
Module REMUW32UnsignedValue.

Theorem calculate_width left right:size(NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.core left right)= 32.
Proof. unfold NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.core. case:(low 32 right==zeros 32);exact(size_low 32 _). Qed.
Theorem calculate_nonzero_value left right:(0<to_Zpos(low 32 right))%Z ->
 to_Zpos(NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.core left right)=(to_Zpos(low 32 left)mod to_Zpos(low 32 right))%Z.
Proof.
 move=>Positive.
 have Clear:(low 32 right==zeros 32)=false.
 { case E:(low 32 right==zeros 32);last reflexivity.
   have Zero:low 32 right=zeros 32 by apply/eqP;exact E.
   rewrite Zero to_Zpos_zeros in Positive. lia. }
 have Nonzero:~~(low 32 right==zeros(size(low 32 right)))by rewrite size_low Clear.
 have Same:size(low 32 right)=size(low 32 left)by rewrite !size_low.
 have Modulo:=@to_Zpos_uremB'(low 32 left)(low 32 right)Same Nonzero.
 unfold NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.core. rewrite Clear -to_Zpos_mod_pow2 Modulo.
 apply Z.mod_small.
 have Bounds:=Z.mod_pos_bound(to_Zpos(low 32 left))(to_Zpos(low 32 right))Positive.
 have DivisorBound:=to_Zpos_bounded(low 32 right). rewrite size_low in DivisorBound. lia.
Qed.
Theorem calculate_value left right:
 to_Zpos(NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.core left right)=
 if Z.eqb(to_Zpos(low 32 right))0 then to_Zpos(low 32 left)
 else(to_Zpos(low 32 left)mod to_Zpos(low 32 right))%Z.
Proof.
 case Zero:(low 32 right==zeros 32).
 - have Word:low 32 right=zeros 32 by apply/eqP;exact Zero.
   have Value:to_Zpos(low 32 right)=0%Z by rewrite Word to_Zpos_zeros.
   unfold NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.core. by rewrite Zero Value Z.eqb_refl.
 - have Nonzero:~~(low 32 right==zeros(size(low 32 right)))by rewrite size_low Zero.
   have Positive:=neq_zeros_to_Zpos_gt0 Nonzero.
   have Clear:(Z.eqb(to_Zpos(low 32 right))0)=false by apply Z.eqb_neq;lia.
   by rewrite Clear(calculate_nonzero_value _ _ Positive).
Qed.
Print Assumptions calculate_width.
Print Assumptions calculate_nonzero_value.
Print Assumptions calculate_value.
End REMUW32UnsignedValue.
