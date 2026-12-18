From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutFixed Require RFPortJointDivLog2Math.
Module RFPortJointDivLog2Range.
Open Scope Z_scope.
Lemma index_normalized depth word:
 RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth(RFPortJointDivLog2Math.RFPortJointDivLog2Math.normalized depth word)=
 RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth word.
Proof.
 destruct depth;first reflexivity.
 cbn[RFPortJointDivLog2Math.RFPortJointDivLog2Math.index].
 unfold RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper,RFPortJointDivLog2Math.RFPortJointDivLog2Math.lower,RFPortJointDivLog2Math.RFPortJointDivLog2Math.normalized.
 rewrite(low_low _ (leqnn _)). reflexivity.
Qed.
Lemma zero_index depth:
 RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth(zeros(RFPortJointDivLog2Math.RFPortJointDivLog2Math.width depth))=0.
Proof.
 induction depth as[|depth IH];first reflexivity.
 cbn[RFPortJointDivLog2Math.RFPortJointDivLog2Math.index].
 unfold RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper,RFPortJointDivLog2Math.RFPortJointDivLog2Math.lower,RFPortJointDivLog2Math.RFPortJointDivLog2Math.normalized.
 rewrite low_zeros high_zeros zeros_is_zero low_zeros. exact IH.
Qed.
Theorem value_zero_index depth word:
 RFPortJointDivLog2Math.RFPortJointDivLog2Math.value depth word=0 ->
 RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth word=0.
Proof.
 move=>Zero. unfold RFPortJointDivLog2Math.RFPortJointDivLog2Math.value in Zero.
 have Bits:=to_Zpos0 Zero.
 unfold RFPortJointDivLog2Math.RFPortJointDivLog2Math.normalized in Bits. rewrite size_low in Bits.
 rewrite <-index_normalized. unfold RFPortJointDivLog2Math.RFPortJointDivLog2Math.normalized. rewrite Bits. exact(zero_index depth).
Qed.
Theorem bounded_value_index depth word bound:
 0<bound ->
 RFPortJointDivLog2Math.RFPortJointDivLog2Math.value depth word<2^bound ->
 0<=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth word<bound.
Proof.
 move=>Bound Value.
 pose proof(RFPortJointDivLog2Math.RFPortJointDivLog2Math.tree_index_range depth word)as Range.
 pose proof(RFPortJointDivLog2Math.RFPortJointDivLog2Math.value_bounds depth word)as Nonnegative.
 destruct(Z.eq_dec(RFPortJointDivLog2Math.RFPortJointDivLog2Math.value depth word)0)as[Zero|Nonzero].
 - rewrite(value_zero_index depth word Zero). lia.
 - assert(Positive:0<RFPortJointDivLog2Math.RFPortJointDivLog2Math.value depth word)by lia.
   pose proof(RFPortJointDivLog2Math.RFPortJointDivLog2Math.tree_lower_bound depth word Positive)as Lower.
   split;first lia.
   destruct(Z_lt_ge_dec(RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth word)bound)as[Less|AtLeast];first exact Less.
   pose proof(Z.pow_le_mono_r 2 bound(RFPortJointDivLog2Math.RFPortJointDivLog2Math.index depth word)ltac:(lia)ltac:(lia))as Powers. lia.
Qed.
Print Assumptions zero_index.
Print Assumptions value_zero_index.
Print Assumptions bounded_value_index.
End RFPortJointDivLog2Range.
