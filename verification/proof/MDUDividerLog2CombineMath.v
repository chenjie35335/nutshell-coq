From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require MDUDividerLog2Math.
Module MDUDividerLog2CombineMath.

Theorem combine_index depth word hi lo:
 size hi=depth ->size lo=depth ->
 to_Zpos hi=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word) ->
 to_Zpos lo=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower depth word) ->
 to_Zpos((if is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word)then lo else hi)++[::~~is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word)])=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth.+1 word.
Proof.
 move=>HiWidth LoWidth Hi Lo.
 cbn[NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index].
 case Zero:(is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word));cbn.
 - rewrite to_Zpos_cat LoWidth Lo. change((NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower depth word)+0*2^Z.of_nat depth)%Z=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.lower depth word)). ring.
 - rewrite to_Zpos_cat HiWidth Hi. change((NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word)+1*2^Z.of_nat depth)%Z=(Z.of_nat(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width depth)+NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index depth(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper depth word))%Z).
   rewrite -NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width_power. ring.
Qed.
Theorem combine_width depth hi lo flag:
 size hi=depth ->size lo=depth ->size((if flag then hi else lo)++[::flag])=depth.+1.
Proof. move=>H L. case:flag=>/=;rewrite size_cat ?H ?L /= addn1;reflexivity. Qed.
Print Assumptions combine_index.
Print Assumptions combine_width.
End MDUDividerLog2CombineMath.
