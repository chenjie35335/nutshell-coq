From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require PC39ObservationViews.
Module PC39ArithmeticViews.


Lemma add_mod_same left right offset:
 low 39 left=low 39 right ->
 ((to_Zpos left+to_Zpos offset)mod 2^39=(to_Zpos right+to_Zpos offset)mod 2^39)%Z.
Proof.
 move=>Same. have Equal:=f_equal to_Zpos Same.
 rewrite -(@to_Zpos_mod_pow2 left 39)-(@to_Zpos_mod_pow2 right 39)in Equal.
 rewrite(Z.add_mod(to_Zpos left)(to_Zpos offset)(2^39)%Z ltac:(discriminate))
 (Z.add_mod(to_Zpos right)(to_Zpos offset)(2^39)%Z ltac:(discriminate))Equal.
 reflexivity.
Qed.
Theorem low39_add_ext left right offset:
 low 39 left=low 39 right ->
 low 39(LoFirrtl.addB_ext left offset)=low 39(LoFirrtl.addB_ext right offset).
Proof.
 move=>Same. apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!to_Zpos_mod_pow2 !LoFirrtl.to_Zpos_addB_ext.
 exact(add_mod_same _ _ _ Same).
Qed.
Theorem add_project kind left right offset:
 PC39ObservationViews.PC39ObservationViews.within39 kind ->low 39 left=low 39 right ->
 RFIndexedView.RFIndexedView.project kind(LoFirrtl.addB_ext left offset)=RFIndexedView.RFIndexedView.project kind(LoFirrtl.addB_ext right offset).
Proof.
 move=>Supported Same. apply(PC39ObservationViews.PC39ObservationViews.low39_project kind _ _ Supported).
 exact(low39_add_ext _ _ _ Same).
Qed.
Lemma modulo64_low39 value:((value mod 2^64)mod 2^39=value mod 2^39)%Z.
Proof.
 symmetry. apply Znumtheory.Zmod_div_mod.
 - vm_compute. reflexivity.
 - vm_compute. reflexivity.
 - exists(2^25)%Z. reflexivity.
Qed.
Theorem sum39_from64 left right offset result_left result_right:
 low 39 left=low 39 right ->
 to_Zpos result_left=((to_Zpos left+to_Zpos offset)mod 2^64)%Z ->
 to_Zpos result_right=((to_Zpos right+to_Zpos offset)mod 2^64)%Z ->
 low 39 result_left=low 39 result_right.
Proof.
 move=>Same Left Right. apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!to_Zpos_mod_pow2 Left Right !modulo64_low39.
 exact(add_mod_same _ _ _ Same).
Qed.
Print Assumptions sum39_from64.
End PC39ArithmeticViews.
