From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require MDUDividerLog2Math.
Module MDUDividerLog2Range.
Open Scope Z_scope.
Lemma index_normalized depth word:
 MDUDividerLog2Math.MDUDividerLog2Math.index depth(MDUDividerLog2Math.MDUDividerLog2Math.normalized depth word)=
 MDUDividerLog2Math.MDUDividerLog2Math.index depth word.
Proof.
 destruct depth;first reflexivity.
 cbn[MDUDividerLog2Math.MDUDividerLog2Math.index].
 unfold MDUDividerLog2Math.MDUDividerLog2Math.upper,MDUDividerLog2Math.MDUDividerLog2Math.lower,MDUDividerLog2Math.MDUDividerLog2Math.normalized.
 rewrite(low_low _ (leqnn _)). reflexivity.
Qed.
Lemma zero_index depth:
 MDUDividerLog2Math.MDUDividerLog2Math.index depth(zeros(MDUDividerLog2Math.MDUDividerLog2Math.width depth))=0.
Proof.
 induction depth as[|depth IH];first reflexivity.
 cbn[MDUDividerLog2Math.MDUDividerLog2Math.index].
 unfold MDUDividerLog2Math.MDUDividerLog2Math.upper,MDUDividerLog2Math.MDUDividerLog2Math.lower,MDUDividerLog2Math.MDUDividerLog2Math.normalized.
 rewrite low_zeros high_zeros zeros_is_zero low_zeros. exact IH.
Qed.
Theorem value_zero_index depth word:
 MDUDividerLog2Math.MDUDividerLog2Math.value depth word=0 ->
 MDUDividerLog2Math.MDUDividerLog2Math.index depth word=0.
Proof.
 move=>Zero. unfold MDUDividerLog2Math.MDUDividerLog2Math.value in Zero.
 have Bits:=to_Zpos0 Zero.
 unfold MDUDividerLog2Math.MDUDividerLog2Math.normalized in Bits. rewrite size_low in Bits.
 rewrite <-index_normalized. unfold MDUDividerLog2Math.MDUDividerLog2Math.normalized. rewrite Bits. exact(zero_index depth).
Qed.
Theorem bounded_value_index depth word bound:
 0<bound ->
 MDUDividerLog2Math.MDUDividerLog2Math.value depth word<2^bound ->
 0<=MDUDividerLog2Math.MDUDividerLog2Math.index depth word<bound.
Proof.
 move=>Bound Value.
 pose proof(MDUDividerLog2Math.MDUDividerLog2Math.tree_index_range depth word)as Range.
 pose proof(MDUDividerLog2Math.MDUDividerLog2Math.value_bounds depth word)as Nonnegative.
 destruct(Z.eq_dec(MDUDividerLog2Math.MDUDividerLog2Math.value depth word)0)as[Zero|Nonzero].
 - rewrite(value_zero_index depth word Zero). lia.
 - assert(Positive:0<MDUDividerLog2Math.MDUDividerLog2Math.value depth word)by lia.
   pose proof(MDUDividerLog2Math.MDUDividerLog2Math.tree_lower_bound depth word Positive)as Lower.
   split;first lia.
   destruct(Z_lt_ge_dec(MDUDividerLog2Math.MDUDividerLog2Math.index depth word)bound)as[Less|AtLeast];first exact Less.
   pose proof(Z.pow_le_mono_r 2 bound(MDUDividerLog2Math.MDUDividerLog2Math.index depth word)ltac:(lia)ltac:(lia))as Powers. lia.
Qed.
Print Assumptions zero_index.
Print Assumptions value_zero_index.
Print Assumptions bounded_value_index.
End MDUDividerLog2Range.
