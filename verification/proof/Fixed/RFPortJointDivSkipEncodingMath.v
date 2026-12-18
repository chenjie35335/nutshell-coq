From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutFixed Require RFPortJointDivSkipMath.
Module RFPortJointDivSkipEncodingMath.

Definition add64 log:=orB(from_nat 7 64)(zext 1 log).
Definition difference left right:=low 7(LoFirrtl.subB_ext left right).
Definition clamp word:=if geB word(zext 1(ones 6))then zext 1(ones 6)else word.
Definition encoded dividend_log divisor_log:=clamp(difference(add64 divisor_log)dividend_log).
Lemma add64_word log:size log= 6 ->add64 log=log++[::true].
Proof.
 case:log=>[|b0[|b1[|b2[|b3[|b4[|b5[|b6 tail]]]]]]];move=>Width;try discriminate Width.
 repeat match goal with b:bool|-_=>destruct b end;vm_compute;reflexivity.
Qed.
Lemma add64_width log:size log= 6 ->size(add64 log)= 7.
Proof. move=>Width. by rewrite(add64_word _ Width)size_cat Width. Qed.
Lemma add64_value log:size log= 6 ->to_Zpos(add64 log)=(64+to_Zpos log)%Z.
Proof.
 move=>Width. rewrite(add64_word _ Width)to_Zpos_cat Width.
 change((to_Zpos log+1*2^6)%Z=(64+to_Zpos log)%Z). ring.
Qed.
Lemma difference_value left right:
 (64<=to_Zpos left<=127)%Z ->(0<=to_Zpos right<=64)%Z ->
 to_Zpos(difference left right)=(to_Zpos left-to_Zpos right)%Z.
Proof.
 move=>Left Right.
 have Nonborrow:~~ltB left right.
 { apply/negP=>Less. have Bound:=(proj1(@to_Zpos_ltB left right))Less. lia. }
 unfold difference. rewrite -to_Zpos_mod_pow2(@LoFirrtl.to_Zpos_subB_ext left right Nonborrow).
 apply Z.mod_small. change(0<=to_Zpos left-to_Zpos right<128)%Z. lia.
Qed.
Lemma clamp_width word:size word= 7 ->size(clamp word)= 7.
Proof.
 move=>Width. unfold clamp. destruct(geB word(zext 1(ones 6)));last exact Width.
 by rewrite size_zext size_ones.
Qed.
Lemma clamp_value word:size word= 7 ->to_Zpos(clamp word)=Z.min 63(to_Zpos word).
Proof.
 move=>Width.
 have Same:size word=size(zext 1(ones 6))by rewrite Width size_zext size_ones.
 have Ones:to_Zpos(zext 1(ones 6))=63%Z by rewrite to_Zpos_zext to_Zpos_ones;vm_compute;reflexivity.
 unfold clamp. rewrite(@to_Zpos_geB_eqn word(zext 1(ones 6))Same)Ones Z.geb_leb.
 case Compare:((63<=?to_Zpos word)%Z).
 - apply Z.leb_le in Compare. rewrite Ones Z.min_l;lia.
 - apply Z.leb_gt in Compare. rewrite Z.min_r;lia.
Qed.
Theorem encoded_width dividend_log divisor_log:
 size divisor_log= 6 ->size(encoded dividend_log divisor_log)= 7.
Proof. move=>Width. apply clamp_width. exact(size_low 7 _). Qed.
Theorem encoded_value dividend_log divisor_log:
 size divisor_log= 6 ->(0<=to_Zpos dividend_log<=64)%Z ->
 to_Zpos(encoded dividend_log divisor_log)=NutFixed.RFPortJointDivSkipMath.RFPortJointDivSkipMath.skip(to_Zpos dividend_log)(to_Zpos divisor_log).
Proof.
 move=>Width Dividend.
 have BRange:=to_Zpos_bounded divisor_log. rewrite Width in BRange.
 have BNonnegative:=@to_Zpos_ge0 divisor_log.
 have Left:(64<=to_Zpos(add64 divisor_log)<=127)%Z.
 { rewrite(add64_value _ Width). change(to_Zpos divisor_log<64)%Z in BRange. lia. }
 unfold encoded. rewrite(clamp_value _ (size_low 7 _))(difference_value _ _ Left Dividend)(add64_value _ Width).
 reflexivity.
Qed.
Theorem encoded_low6_value dividend_log divisor_log:
 size divisor_log= 6 ->(0<=to_Zpos dividend_log<=64)%Z ->
 to_Zpos(low 6(encoded dividend_log divisor_log))=NutFixed.RFPortJointDivSkipMath.RFPortJointDivSkipMath.skip(to_Zpos dividend_log)(to_Zpos divisor_log).
Proof.
 move=>Width Dividend.
 have Nonnegative:=@to_Zpos_ge0 divisor_log.
 have[Bounds _]:=NutFixed.RFPortJointDivSkipMath.RFPortJointDivSkipMath.skip_bounds _ _ Dividend Nonnegative.
 rewrite -to_Zpos_mod_pow2(encoded_value _ _ Width Dividend).
 apply Z.mod_small. change(0<=NutFixed.RFPortJointDivSkipMath.RFPortJointDivSkipMath.skip(to_Zpos dividend_log)(to_Zpos divisor_log)<64)%Z. lia.
Qed.
Print Assumptions add64_word.
Print Assumptions encoded_value.
Print Assumptions encoded_low6_value.
End RFPortJointDivSkipEncodingMath.
