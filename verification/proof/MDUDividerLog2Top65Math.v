From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require MDUDividerLog2Math MDUDividerLog2Range.
Module MDUDividerLog2Top65Math.
Module M:=MDUDividerLog2Math.MDUDividerLog2Math.
Module R:=MDUDividerLog2Range.MDUDividerLog2Range.
Lemma lower64 word:M.lower 6 word=low 64 word.
Proof.
 unfold M.lower,M.normalized. change(low 64(low 128 word)=low 64 word).
 exact(low_low _ (Logic.eq_refl true:64<=128)).
Qed.
Lemma value65 word:size word= 65 ->M.value 7 word=to_Zpos word.
Proof.
 move=>Width. unfold M.value,M.normalized.
 change(to_Zpos(low 128 word)=to_Zpos word).
 have Bound:size word<=128 by rewrite Width.
 rewrite(low_oversize Bound)to_Zpos_cat to_Zpos_zeros. ring.
Qed.
Lemma bit64_high word:size word= 65 ->extract 64 64 word=high 1 word.
Proof.
 move=>Width. unfold extract. change(high 1(low 65 word)=high 1 word).
 have Low:low 65 word=word by rewrite -Width low_size.
 by rewrite Low.
Qed.
Theorem upper64_value word:size word= 65 ->
 to_Zpos(M.upper 6 word)=to_Zpos(extract 64 64 word).
Proof.
 move=>Width.
 have Generic:=M.decomposition 6 word.
 rewrite(value65 word Width)M.lower_value M.upper_value lower64 in Generic.
 have Actual:=@to_Zpos_low_high word 64 1 ltac:(by rewrite Width).
 rewrite -(bit64_high word Width)in Actual.
 change(to_Zpos word=(to_Zpos(low 64 word)+to_Zpos(M.upper 6 word)*2^64)%Z)in Generic.
 have Power:(0<2^64)%Z by apply Z.pow_pos_nonneg;lia.
 nia.
Qed.
Lemma same_value_zero left right:to_Zpos left=to_Zpos right ->is_zero left=is_zero right.
Proof.
 move=>Value. case L:(is_zero left);case R:(is_zero right);try reflexivity.
 - have Zero:=is_zero_to_Zpos L. have Positive:=M.nonzero_positive right R. lia.
 - have Zero:=is_zero_to_Zpos R. have Positive:=M.nonzero_positive left L. lia.
Qed.
Theorem upper64_zero word:size word= 65 ->
 is_zero(M.upper 6 word)=is_zero(extract 64 64 word).
Proof. move=>Width. apply same_value_zero. exact(upper64_value word Width). Qed.
Theorem upper64_index word:size word= 65 ->M.index 6(M.upper 6 word)=0%Z.
Proof.
 move=>Width.
 have BitBound:=to_Zpos_bounded(extract 64 64 word).
 rewrite size_extract in BitBound.
 change(to_Zpos(extract 64 64 word)<2)%Z in BitBound.
 have Bound:(M.value 6(M.upper 6 word)<2^1)%Z.
 { rewrite M.upper_value(upper64_value word Width). exact BitBound. }
 have Range:=R.bounded_value_index 6(M.upper 6 word)1 ltac:(lia)Bound.
 lia.
Qed.
Theorem top65_index word:size word= 65 ->
 M.index 7 word=(if is_zero(extract 64 64 word)then M.index 6(low 64 word)else 64)%Z.
Proof.
 move=>Width.
 change((if is_zero(M.upper 6 word)then M.index 6(M.lower 6 word)else 64+M.index 6(M.upper 6 word))%Z=(if is_zero(extract 64 64 word)then M.index 6(low 64 word)else 64)%Z).
 rewrite(upper64_zero word Width)(upper64_index word Width)lower64.
 case:(is_zero(extract 64 64 word));reflexivity.
Qed.
Theorem top65_range word:size word= 65 ->(0<=M.index 7 word<=64)%Z.
Proof.
 move=>Width. have Bound:=to_Zpos_bounded word. rewrite Width in Bound.
 have Range:=R.bounded_value_index 7 word 65 ltac:(lia)ltac:(rewrite(value65 word Width);exact Bound).
 lia.
Qed.
Print Assumptions upper64_value.
Print Assumptions top65_index.
Print Assumptions top65_range.
End MDUDividerLog2Top65Math.
