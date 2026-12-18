From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import CommitPCContract.
Module CSRPortIFUPlusFour.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma keep x:low 2 (LoFirrtl.addB_ext x [::false;false;true])=low 2 x.
Proof.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!(to_Zpos_mod_pow2 _ 2) LoFirrtl.to_Zpos_addB_ext.
 change ((to_Zpos x + 1 * 4) mod 4 = to_Zpos x mod 4)%Z.
 apply Z.mod_add. discriminate.
Qed.
Lemma head x y:size x= 39 -> low 2 (x++y)=low 2 x.
Proof.
 destruct x as [|a [|b l]];try discriminate.
 by rewrite !low_cons !low0.
Qed.
Theorem advance x:
 low 2 (CommitPCContract.CommitPCContract.pc_sign_extension39
   (LoCircuit.LoCircuit.fit (Fuint 39) (LoFirrtl.addB_ext x [::false;false;true])))=low 2 x.
Proof.
 rewrite /CommitPCContract.CommitPCContract.pc_sign_extension39 fit_uint_low
    (low_low _ (Logic.eq_refl true:2<=64)).
 rewrite head;last by rewrite fit_uint_low size_low.
 by rewrite fit_uint_low (low_low _ (Logic.eq_refl true:2<=39)) keep.
Qed.
Print Assumptions advance.
End CSRPortIFUPlusFour.
