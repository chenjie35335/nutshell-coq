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
From NutFixed Require Import CSRPortPCResolved CSRPortPCSumWidth.
Module CSRPortPCTrapMath.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCSumWidth.CSRPortPCSumWidth.
Definition stripped q:=C.fit (Fuint 64) (false::false::extract 63 2 q).
Lemma head q:low 2 (stripped q)=zeros 2.
Proof.
 rewrite /stripped fit_uint_low (low_low _ (Logic.eq_refl true:2<=64)).
 by rewrite !low_cons low0.
Qed.
Lemma exact_base q:low 2 q=zeros 2 ->stripped q=low 64 q.
Proof.
 move=> Bits.
 have B:low 2 (low 64 q)=zeros 2 by rewrite (low_low _ (Logic.eq_refl true:2<=64)).
 have Cut:low 2 (low 64 q)++high 62 (low 64 q)=low 64 q by apply cat_low_high;rewrite size_low.
 rewrite B in Cut. change (C.fit (Fuint 64) (zeros 2 ++ high 62 (low 64 q))=low 64 q).
 by rewrite Cut fit_uint_low (low_low _ (leqnn 64)).
Qed.
Lemma mode p q:stripped q=pc (low 39 p) ->low 2 p=zeros 2.
Proof.
 move=> A. have W:size (low 39 p)= 39 by rewrite size_low.
 have E:=proj2 (proj1 (same _ _ W) A).
 have H:=f_equal (low 2) E.
 by rewrite !(low_low _ (Logic.eq_refl true:2<=39)) head in H.
Qed.
Theorem criterion p q:low 39 p=low 39 q ->
 (stripped q=pc (low 39 p) <-> low 2 p=zeros 2 /\ canonical (low 64 q)).
Proof.
 move=> Equal. have H:=f_equal (low 2) Equal.
 rewrite !(low_low _ (Logic.eq_refl true:2<=39)) in H.
 unfold canonical. rewrite (low_low _ (Logic.eq_refl true:39<=64)) -Equal.
 split.
 - move=> A. have Bits:=mode p q A. split;first exact Bits.
   rewrite (exact_base _ (Logic.eq_trans (Logic.eq_sym H) Bits)) in A. exact A.
 move=> [Bits A]. by rewrite (exact_base _ (Logic.eq_trans (Logic.eq_sym H) Bits)).
Qed.
Print Assumptions criterion.
End CSRPortPCTrapMath.
