From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require MDUDividerLog2Math.
Module MDUDividerLog2CombineMath.
Module M:=MDUDividerLog2Math.MDUDividerLog2Math.
Theorem combine_index depth word hi lo:
 size hi=depth ->size lo=depth ->
 to_Zpos hi=M.index depth(M.upper depth word) ->
 to_Zpos lo=M.index depth(M.lower depth word) ->
 to_Zpos((if is_zero(M.upper depth word)then lo else hi)++[::~~is_zero(M.upper depth word)])=M.index depth.+1 word.
Proof.
 move=>HiWidth LoWidth Hi Lo.
 cbn[M.index].
 case Zero:(is_zero(M.upper depth word));cbn.
 - rewrite to_Zpos_cat LoWidth Lo. change((M.index depth(M.lower depth word)+0*2^Z.of_nat depth)%Z=M.index depth(M.lower depth word)). ring.
 - rewrite to_Zpos_cat HiWidth Hi. change((M.index depth(M.upper depth word)+1*2^Z.of_nat depth)%Z=(Z.of_nat(M.width depth)+M.index depth(M.upper depth word))%Z).
   rewrite -M.width_power. ring.
Qed.
Theorem combine_width depth hi lo flag:
 size hi=depth ->size lo=depth ->size((if flag then hi else lo)++[::flag])=depth.+1.
Proof. move=>H L. case:flag=>/=;rewrite size_cat ?H ?L /= addn1;reflexivity. Qed.
Print Assumptions combine_index.
Print Assumptions combine_width.
End MDUDividerLog2CombineMath.
