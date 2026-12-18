From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
Module RFPortJointDivLog2Math.
Open Scope Z_scope.
Fixpoint width depth:nat:=match depth with O=>1%nat|S d=>Nat.add(width d)(width d)end.
Definition normalized depth word:=low(width depth)word.
Definition lower depth word:=low(width depth)(normalized(S depth)word).
Definition upper depth word:=high(width depth)(normalized(S depth)word).
Definition value depth word:=to_Zpos(normalized depth word).
Fixpoint index depth word:Z:=match depth with O=>0|S d=>
 if is_zero(upper d word)then index d(lower d word)
 else Z.of_nat(width d)+index d(upper d word)end.
Lemma width_positive depth:Nat.lt 0(width depth).
Proof. induction depth;cbn[width];lia. Qed.
Lemma width_power depth:Z.of_nat(width depth)=2^Z.of_nat depth.
Proof.
 induction depth as[|depth IH];first reflexivity.
 cbn[width]. rewrite Nat2Z.inj_add IH Nat2Z.inj_succ. rewrite Z.pow_succ_r;last lia. ring.
Qed.
Lemma normalized_sized depth word:size word=width depth ->normalized depth word=word.
Proof. move=>Size. unfold normalized. rewrite -Size low_size. reflexivity. Qed.
Lemma lower_value depth word:value depth(lower depth word)=to_Zpos(lower depth word).
Proof. unfold value. rewrite normalized_sized;first reflexivity. apply size_low. Qed.
Lemma upper_value depth word:value depth(upper depth word)=to_Zpos(upper depth word).
Proof. unfold value. rewrite normalized_sized;first reflexivity. apply size_high. Qed.
Lemma value_bounds depth word:0<=value depth word<2^Z.of_nat(width depth).
Proof.
 unfold value. split;first apply to_Zpos_ge0.
 pose proof(to_Zpos_bounded(normalized depth word))as B.
 unfold normalized in B. rewrite size_low in B. exact B.
Qed.
Lemma decomposition depth word:
 value(S depth)word=value depth(lower depth word)+value depth(upper depth word)*2^Z.of_nat(width depth).
Proof.
 rewrite lower_value upper_value. unfold value,lower,upper.
 apply to_Zpos_low_high. unfold normalized. rewrite size_low. reflexivity.
Qed.
Lemma nonzero_positive word:is_zero word=false ->0<to_Zpos word.
Proof.
 move=>Nonzero. pose proof(@to_Zpos_ge0 word)as Nonnegative.
 destruct(Z.eq_dec(to_Zpos word)0)as[Zero|Positive];last lia.
 have Bits:=to_Zpos0 Zero. rewrite Bits zeros_is_zero in Nonzero. discriminate Nonzero.
Qed.
Theorem tree_bounds depth word:
 0<=index depth word<Z.of_nat(width depth) /\
 value depth word<2^(index depth word+1) /\
 (0<value depth word ->2^index depth word<=value depth word).
Proof.
 revert word. induction depth as[|depth IH];intro word.
 - pose proof(value_bounds 0 word)as Bound.
   change(0<=0<1 /\value 0 word<2^1 /\(0<value 0 word ->2^0<=value 0 word)).
   change(0<=value 0 word<2)in Bound. repeat split;lia.
 - destruct(IH(lower depth word))as[LI[LU LL]].
   destruct(IH(upper depth word))as[HI[HU HL]].
   pose proof(value_bounds depth(lower depth word))as LB.
   pose proof(value_bounds depth(upper depth word))as HB.
   pose proof(decomposition depth word)as Decomp.
   pose proof(width_positive depth)as WidthPositive.
   assert(W:0<Z.of_nat(width depth))by lia.
   assert(Power:0<2^Z.of_nat(width depth))by(apply Z.pow_pos_nonneg;lia).
   change(0<=(if is_zero(upper depth word)then index depth(lower depth word)else Z.of_nat(width depth)+index depth(upper depth word))<Z.of_nat(Nat.add(width depth)(width depth)) /\
    value(S depth)word<2^((if is_zero(upper depth word)then index depth(lower depth word)else Z.of_nat(width depth)+index depth(upper depth word))+1) /\
    (0<value(S depth)word ->2^(if is_zero(upper depth word)then index depth(lower depth word)else Z.of_nat(width depth)+index depth(upper depth word))<=value(S depth)word)).
   rewrite Nat2Z.inj_add.
   destruct(is_zero(upper depth word))eqn:Zero.
   + pose proof(is_zero_to_Zpos Zero)as HZero.
     rewrite <-upper_value in HZero. rewrite HZero in Decomp.
     replace(value(S depth)word)with(value depth(lower depth word))by nia.
     repeat split;lia.
   + assert(HPositive:0<value depth(upper depth word)).
     { rewrite upper_value. exact(@nonzero_positive _ Zero). }
     specialize(HL HPositive).
     assert(LowerPower:2^(Z.of_nat(width depth)+index depth(upper depth word))=
       2^Z.of_nat(width depth)*2^index depth(upper depth word)).
     { apply Z.pow_add_r;lia. }
     assert(UpperPower:2^(Z.of_nat(width depth)+index depth(upper depth word)+1)=
       2^Z.of_nat(width depth)*2^(index depth(upper depth word)+1)).
     { rewrite <-Z.add_assoc. apply Z.pow_add_r;lia. }
     rewrite LowerPower UpperPower. repeat split;nia.
Qed.
Corollary tree_index_range depth word:0<=index depth word<2^Z.of_nat depth.
Proof. rewrite <-width_power. exact(proj1(tree_bounds depth word)). Qed.
Corollary tree_upper_bound depth word:value depth word<2^(index depth word+1).
Proof. exact(proj1(proj2(tree_bounds depth word))). Qed.
Corollary tree_lower_bound depth word:0<value depth word ->2^index depth word<=value depth word.
Proof. exact(proj2(proj2(tree_bounds depth word))). Qed.
Print Assumptions tree_bounds.
Print Assumptions tree_index_range.
Print Assumptions tree_upper_bound.
Print Assumptions tree_lower_bound.
End RFPortJointDivLog2Math.
