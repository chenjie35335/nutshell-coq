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
From NutFixed Require Import CSRPortPCDestination CSRPortPCIndirect CSRPortPCAddWidth CSRPortPCSumWidth CSRPortPCResolved.
Module CSRPortPCJumpSources.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCDestination.CSRPortPCDestination CSRPortPCIndirect.CSRPortPCIndirect
 CSRPortPCAddWidth.CSRPortPCAddWidth CSRPortPCSumWidth.CSRPortPCSumWidth CSRPortPCResolved.CSRPortPCResolved.
Definition source s a b k:Prop:=
 match k with
 |Offset=>low 39 (Store.acc 19147%num s)=low 39 a /\ low 39 (Store.acc 52564%num s)=low 39 b
 |Indirect=>low 39 (base s)=low 39 a /\ low 39 (Store.acc 52564%num s)=low 39 b
 |Jump|Call=>low 39 (base s)=low 39 a /\ low 39 b=zeros 39
 |_=>False
 end.
Definition projected s:=C.fit (Fuint 64) (Store.acc 19528%num s).
Lemma add_zero p q w:low 39 p=low 39 q ->low 39 w=zeros 39 ->
 low 39 p=low 39 (LoFirrtl.addB_ext q w).
Proof.
 move=> P W. have A:low 39 [::]=low 39 w by rewrite W.
 have E:=add p [::] q w P A.
 rewrite -E fit_uint_low (low_low _ (Logic.eq_refl true:39<=64)).
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!(to_Zpos_mod_pow2 _ 39) LoFirrtl.to_Zpos_addB_ext.
 have Zero:to_Zpos [::]=0%Z by reflexivity. by rewrite Zero Z.add_0_r.
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma values k a b:source s a b k ->lsb (LoFirrtl.addB_ext a b)=false ->
 low 39 (value s k)=low 39 (LoFirrtl.addB_ext a b).
Proof.
 move=> H E. destruct k;try contradiction;move:H=>[A B].
 - exact (add _ _ _ _ A B).
 - rewrite /value (selected56224 snap). apply keep_even;last exact E.
   + by rewrite /base fit_uint_low size_low.
   exact (add_zero _ _ _ A B).
 - rewrite /value (selected56240 snap). apply keep_even;last exact E.
   + by rewrite /base fit_uint_low size_low.
   exact (add_zero _ _ _ A B).
 rewrite /value (selected65117 snap). apply keep_even;last exact E.
 - by rewrite /target fit_uint_low size_low.
 exact (add _ _ _ _ A B).
Qed.
Theorem choice a b:source s a b (route s) -> lsb (LoFirrtl.addB_ext a b)=false ->
 (projected s=pc (low 39 (LoFirrtl.addB_ext a b)) <-> canonical (projected s)).
Proof.
 move=> Pick Even. rewrite same;last by rewrite size_low.
 split;first exact (@proj1 _ _). move=> C0. split;first exact C0.
 rewrite /projected (CSRPortPCDestination.CSRPortPCDestination.actual snap) fit_uint_low
  (low_low _ (Logic.eq_refl true:39<=64)).
 exact (values _ _ _ Pick Even).
Qed.
End Snap.
Print Assumptions choice.
End CSRPortPCJumpSources.
