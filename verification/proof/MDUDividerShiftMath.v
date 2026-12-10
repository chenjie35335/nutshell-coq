From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ParameterizedRFTransitionCone.
Module MDUDividerShiftMath.
Definition shifted dividend counter:=zext((Nat.pow 2(size counter)-1)-to_nat counter)(zeros(to_nat counter)++dividend).
Theorem shifted_size dividend counter:
 size dividend= 65 ->size counter= 6 ->size(shifted dividend counter)= 128.
Proof.
 move=>Dividend Counter.
 have Count:=to_nat_bounded counter. rewrite Counter in Count.
 have CountLE:to_nat counter<=63 by rewrite -ltnS.
 rewrite /shifted size_zext size_cat size_zeros Dividend Counter.
 change((to_nat counter+65)+(63-to_nat counter)= 128).
 by rewrite addnAC(subnKC CountLE).
Qed.
Theorem shifted_value dividend counter:
 to_Zpos(shifted dividend counter)=(to_Zpos dividend*2^Z.of_nat(to_nat counter))%Z.
Proof.
 rewrite /shifted to_Zpos_zext to_Zpos_cat to_Zpos_zeros size_zeros. ring.
Qed.
Theorem initialized_value dividend counter:
 size dividend= 65 ->size counter= 6 ->
 to_Zpos(LoCircuit.LoCircuit.fit(Fuint 129)(zext 1(LoCircuit.LoCircuit.fit(Fuint 128)(shifted dividend counter))))=
 (to_Zpos dividend*2^Z.of_nat(to_nat counter))%Z.
Proof.
 move=>Dividend Counter.
 have Width:=shifted_size dividend counter Dividend Counter.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 128 _ Width).
 have Extended:size(zext 1(shifted dividend counter))= 129 by rewrite size_zext Width.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 129 _ Extended)to_Zpos_zext.
 exact(shifted_value dividend counter).
Qed.
Print Assumptions shifted_size.
Print Assumptions shifted_value.
Print Assumptions initialized_value.
End MDUDividerShiftMath.
