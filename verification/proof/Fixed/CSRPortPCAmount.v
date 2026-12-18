From Coq Require Import List ZArith Lia.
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
From NutFixed Require Import CSRPortPCSumWidth.
Module CSRPortPCAmount.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCSumWidth.CSRPortPCSumWidth.
Lemma size_choice p a b:
 low 39 (LoFirrtl.addB_ext p (delta a))=low 39 (LoFirrtl.addB_ext p (delta b)) -> a=b.
Proof.
 move=> E. have A:=f_equal to_Zpos E.
 rewrite -!(to_Zpos_mod_pow2 _ 39) !LoFirrtl.to_Zpos_addB_ext in A.
 have D:forall c,to_Zpos (delta c)=(if c then 2%Z else 4%Z) by destruct c.
 rewrite !D in A.
 change (((to_Zpos p + (if a then 2 else 4)) mod 549755813888)%Z =
         ((to_Zpos p + (if b then 2 else 4)) mod 549755813888)%Z) in A.
 destruct a,b;try reflexivity;rewrite !Z.mod_eq in A;try discriminate;lia.
Qed.
Theorem exact_size p u b:size p= 39 ->
 let a:=PCPortReference.PCPortReference.sequential (pc p) u in
 (a=pc (low 39 (LoFirrtl.addB_ext p (delta b))) <->
  canonical a /\ is_zero (Store.acc 19533%num u)=b).
Proof.
 move=> W a. rewrite same;last by rewrite size_low.
 have A:low 39 a=low 39 (LoFirrtl.addB_ext p (delta (is_zero (Store.acc 19533%num u)))):=
    increment p u _ W Logic.eq_refl.
 rewrite A. split;move=> [Canon Match];split;try exact Canon.
 - exact (size_choice _ _ _ Match).
 by rewrite Match.
Qed.
Print Assumptions exact_size.
End CSRPortPCAmount.
