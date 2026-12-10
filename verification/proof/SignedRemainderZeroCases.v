From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module SignedRemainderZeroCases.
Lemma divisor_zero left:sremB left(zeros 64)=left.
Proof.
 rewrite /sremB absB_zeros udivB0.
 change((if msb left then negB(absB left)else absB left)=left).
 rewrite /absB. case:(msb left);first exact(negB_involutive left).
 reflexivity.
Qed.
Lemma divisor_minus_one left:size left=64 ->sremB left(ones 64)=zeros 64.
Proof.
 move=>Width.
 have Larger:1<size left by rewrite Width.
 have Same:size left=size(ones 64)by rewrite Width size_ones.
 have Value:=@to_Z_sremB_full left (ones 64) Larger Same.
 have Minus:to_Z(ones 64)=(-1)%Z by vm_compute.
 rewrite Minus in Value.
 rewrite (Z.rem_opp_r' (to_Z left) 1) Z.rem_1_r in Value.
 have Zero:=to_Z0 Value. by rewrite size_sremB Width in Zero.
Qed.
(* The reference's erroneous signed-DIV overflow comparison also appears in
   REM, but its selected zero is correct for every dividend when rs2=-1. *)
Theorem extra_overflow_guard_harmless left right guard:
 size left=64 ->(guard=true ->right=ones 64) ->
 (if guard then zeros 64 else low 64(sremB left right))=low 64(sremB left right).
Proof.
 move=>Width Guard. case G:guard;last reflexivity.
 rewrite(Guard G)(divisor_minus_one left Width).
 by rewrite low_zeros.
Qed.
Print Assumptions divisor_zero.
Print Assumptions divisor_minus_one.
Print Assumptions extra_overflow_guard_harmless.
End SignedRemainderZeroCases.
