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
From NutFixed Require Import CSRPortPCSumWidth CSRPortPCIndirect.
Module CSRPortPCAddWidth.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCSumWidth.CSRPortPCSumWidth CSRPortPCIndirect.CSRPortPCIndirect.
Lemma add a b c d:low 39 a=low 39 c ->low 39 b=low 39 d ->
 low 39 (C.fit (Fuint 64) (LoFirrtl.addB_ext a b))=low 39 (LoFirrtl.addB_ext c d).
Proof.
 move=> A B. rewrite fit_uint_low (low_low _ (Logic.eq_refl true:39<=64)) (plus a c b b A Logic.eq_refl).
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 have Eq:=f_equal to_Zpos B. rewrite -!(to_Zpos_mod_pow2 _ 39) in Eq.
 rewrite -!(to_Zpos_mod_pow2 _ 39) !LoFirrtl.to_Zpos_addB_ext.
 rewrite -Z.add_mod_idemp_r;last discriminate. by rewrite Eq Z.add_mod_idemp_r;last discriminate.
Qed.
Lemma plain a:size a= 64 ->lsb a=false ->align a=a.
Proof.
 move=> W E. have Head:low 1 a=[::false].
 { rewrite -E. destruct a as [|b a];first reflexivity.
   by rewrite low_cons low0. }
 unfold align. change (C.fit (Fuint 64) (false::high 63 (low 64 a))=a).
 have Same:low 64 a=a by rewrite -W low_size.
 rewrite Same. change (C.fit (Fuint 64) ([::false]++high 63 a)=a).
 rewrite -Head cat_low_high;first by rewrite fit_uint_low Same. by rewrite W.
Qed.
Lemma keep_even a p:size a= 64 ->low 39 a=low 39 p ->lsb p=false ->
 low 39 (align a)=low 39 p.
Proof.
 move=> Width A Even. have D v:lsb (low 39 v)=lsb v by destruct v.
 have Bit:lsb a=false by rewrite -(D a) A (D p).
 by rewrite (plain _ Width Bit).
Qed.
Print Assumptions keep_even.
End CSRPortPCAddWidth.
