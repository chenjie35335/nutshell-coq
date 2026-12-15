From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require DIVUW32UnsignedValue REMUW32UnsignedValue Word32SignExtensionFacts.
Module UnsignedWordResultAgreement.



Theorem quotient word left right:
 to_Zpos word=(if Z.eqb(to_Zpos(low 32 right))0 then 2^64-1
 else to_Zpos(low 32 left)/to_Zpos(low 32 right))%Z ->
 NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word=NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.calculate left right.
Proof.
 move=>Value.
 have Low:low 32 word=NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.core left right.
 { apply to_Zpos_inj_ss;first by rewrite size_low(DIVUW32UnsignedValue.DIVUW32UnsignedValue.calculate_width left right).
   rewrite -to_Zpos_mod_pow2 Value(DIVUW32UnsignedValue.DIVUW32UnsignedValue.total_value left right).
   case Zero:(Z.eqb(to_Zpos(low 32 right))0).
   - vm_compute. reflexivity.
   - apply Z.mod_small.
     have Nonzero:to_Zpos(low 32 right)<>0%Z by apply Z.eqb_neq;exact Zero.
     have A:=@to_Zpos_ge0(low 32 left).
     have B:=@to_Zpos_ge0(low 32 right).
     have Bound:=to_Zpos_bounded(low 32 left). rewrite size_low in Bound.
     split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[lia|nia]]. }
 unfold NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate. rewrite Low.
 have Width:=DIVUW32UnsignedValue.DIVUW32UnsignedValue.calculate_width left right.
 have Keep:low 32(NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.core left right)=NutProof.ReferenceDIVUWActualArithmetic.ReferenceDIVUWActualArithmetic.core left right by rewrite -{1}Width low_size.
 by rewrite Keep.
Qed.
Theorem remainder word left right:
 to_Zpos word=(if Z.eqb(to_Zpos(low 32 right))0 then to_Zpos(low 32 left)
 else to_Zpos(low 32 left)mod to_Zpos(low 32 right))%Z ->
 NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate word=NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.calculate left right.
Proof.
 move=>Value.
 have Low:low 32 word=NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.core left right.
 { apply to_Zpos_inj_ss;first by rewrite size_low(REMUW32UnsignedValue.REMUW32UnsignedValue.calculate_width left right).
   rewrite -to_Zpos_mod_pow2 Value(REMUW32UnsignedValue.REMUW32UnsignedValue.calculate_value left right).
   apply Z.mod_small.
   case Zero:(Z.eqb(to_Zpos(low 32 right))0).
   - have A:=@to_Zpos_ge0(low 32 left).
     have Bound:=to_Zpos_bounded(low 32 left). rewrite size_low in Bound. lia.
   - have Nonzero:to_Zpos(low 32 right)<>0%Z by apply Z.eqb_neq;exact Zero.
     have B:=@to_Zpos_ge0(low 32 right).
     have Bounds:=Z.mod_pos_bound(to_Zpos(low 32 left))(to_Zpos(low 32 right))ltac:(lia).
     have Bound:=to_Zpos_bounded(low 32 right). rewrite size_low in Bound. lia. }
 unfold NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate. rewrite Low.
 have Width:=REMUW32UnsignedValue.REMUW32UnsignedValue.calculate_width left right.
 have Keep:low 32(NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.core left right)=NutProof.ReferenceREMUWActualArithmetic.ReferenceREMUWActualArithmetic.core left right by rewrite -{1}Width low_size.
 by rewrite Keep.
Qed.
Print Assumptions quotient.
Print Assumptions remainder.
End UnsignedWordResultAgreement.
