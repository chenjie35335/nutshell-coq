From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import RFPortJointPC PCPortReference CommitPCContract.
From NutFixed Require Import CSRPortPCResolved.
Module CSRPortPCSumWidth.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCResolved.CSRPortPCResolved.
Definition canonical a:=a=pc (low 39 a).
Lemma keep p:size p= 39 ->low 39 (pc p)=p.
Proof.
 move=> W. rewrite /pc /CommitPCContract.CommitPCContract.pc_sign_extension39 fit_uint_low.
 by rewrite (low_low _ (Logic.eq_refl true:39<=64)) (@low_size_cat _ _ _ W).
Qed.
Lemma same p a:size p= 39 ->(a=pc p <-> canonical a /\ low 39 a=p).
Proof.
 move=> W. split;first by move=> ->;rewrite /canonical (keep _ W).
 move=> [K Eq]. by rewrite /canonical Eq in K.
Qed.
Lemma plus p q i j:low 39 p=low 39 q ->to_Zpos i=to_Zpos j ->
 low 39 (LoFirrtl.addB_ext p i)=low 39 (LoFirrtl.addB_ext q j).
Proof.
 move=> P I. apply to_Zpos_inj_ss;first by rewrite !size_low.
 have Eq:=f_equal to_Zpos P. rewrite -!(to_Zpos_mod_pow2 _ 39) in Eq.
 rewrite -!(to_Zpos_mod_pow2 _ 39) !LoFirrtl.to_Zpos_addB_ext I.
 rewrite -Z.add_mod_idemp_l;last discriminate.
 by rewrite Eq Z.add_mod_idemp_l;last discriminate.
Qed.
Definition delta (b:bool):=if b then [::false;true] else [::false;false;true].
Lemma increment p u b:size p= 39 -> is_zero (Store.acc 19533%num u)=b ->
 low 39 (PCPortReference.PCPortReference.sequential (pc p) u)=low 39 (LoFirrtl.addB_ext p (delta b)).
Proof.
 move=> W Eq. rewrite /PCPortReference.PCPortReference.sequential pc_fit fit_uint_low
 (low_low _ (Logic.eq_refl true:39<=64)).
 apply plus.
 - rewrite (keep _ W). by rewrite -W low_size.
 by rewrite /PCPortReference.PCPortReference.inc Eq;destruct b.
Qed.
Print Assumptions increment.
End CSRPortPCSumWidth.
