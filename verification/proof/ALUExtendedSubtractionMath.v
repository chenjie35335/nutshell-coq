From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require ALUComparisonMath.
Module ALUExtendedSubtractionMath.
Definition extended_subtract left right:=
 low(size left).+1(LoFirrtl.addB_ext(LoFirrtl.addB_ext left(invB right))[::true]).
Definition carry_result left right:=
 rcons(adcB true left(invB right)).2(adcB true left(invB right)).1.
Theorem extended_subtract_is_carry_result left right:
 size left=size right ->extended_subtract left right=carry_result left right.
Proof.
 move=>Width.
 have Equal:size left=size(invB right) by rewrite size_invB Width.
 have LowSize:size(adcB true left(invB right)).2=size left by rewrite size_adcB -Equal minnn.
 have ResultSize:size(carry_result left right)=(size left).+1 by rewrite /carry_result size_rcons LowSize.
 have Value:=@to_Zpos_adcB left(invB right)true Equal.
 have ResultValue:to_Zpos(carry_result left right)=(to_Zpos left+to_Zpos(invB right)+1)%Z.
 { rewrite /carry_result to_Zpos_rcons LowSize. rewrite Value. change((1+to_Zpos left+to_Zpos(invB right))%Z=(to_Zpos left+to_Zpos(invB right)+1)%Z). lia. }
 apply to_Zpos_inj_ss;first by rewrite /extended_subtract size_low ResultSize.
 rewrite /extended_subtract -to_Zpos_mod_pow2 !LoFirrtl.to_Zpos_addB_ext.
 change(((to_Zpos left+to_Zpos(invB right)+1)mod 2^Z.of_nat(size left).+1)%Z=to_Zpos(carry_result left right)).
 rewrite -ResultValue -ResultSize. apply Z.mod_small. split;[exact(@to_Zpos_ge0 (carry_result left right))|exact(to_Zpos_bounded(carry_result left right))].
Qed.
Theorem unsigned_compare left right:
 size left=size right ->
 ~~nth false(extended_subtract left right)(size left)=(to_Zpos left <?to_Zpos right)%Z.
Proof.
 move=>Width. rewrite(extended_subtract_is_carry_result left right Width)/carry_result nth_rcons.
 have LowSize:size(adcB true left(invB right)).2=size left by rewrite size_adcB size_invB -Width minnn.
 rewrite LowSize ltnn eqxx.
 exact(ALUComparisonMath.ALUComparisonMath.unsigned_from_subtract_carry left right Width).
Qed.
Theorem signed_compare left right:
 size left=size right ->
 xorb(xorb(msb left)(msb right))(~~nth false(extended_subtract left right)(size left))=
 (to_Z left <?to_Z right)%Z.
Proof.
 move=>Width. rewrite(extended_subtract_is_carry_result left right Width)/carry_result nth_rcons.
 have LowSize:size(adcB true left(invB right)).2=size left by rewrite size_adcB size_invB -Width minnn.
 rewrite LowSize ltnn eqxx.
 exact(ALUComparisonMath.ALUComparisonMath.signed_from_subtract_carry left right Width).
Qed.
End ALUExtendedSubtractionMath.
