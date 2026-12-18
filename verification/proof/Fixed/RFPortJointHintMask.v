From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.

From NutFixed Require Import RFPortCSRFormat.
From NutFixed Require Import RFPortCSRImmediate.
From NutFixed Require Import RFPortJointWBShort RFPortJointWBWidth RFPortJointWBPins RFPortJointWBZero
 RFPortJointWBTable RFPortJointWBEvaluate RFPortJointKindInverse RFPortJointField CSRPortPriority.
From NutFixed Require Import RFPortJointDiscard CSRPortDecoderTable.
From NutFixed Require Import RFPortJointWBMatch.
From NutProof Require DecoderMaskProjection.
Module RFJointHintMask.
Lemma clear n v : size v=n -> andB (zeros n) v=zeros n.
Proof. move=> Eq. have V:=and0B v. by rewrite Eq in V. Qed.
Lemma low_field n x y:
 low n x=low n y ->
 forall w, high 5 (low (n+5) w)=zeros 5 ->
 andB (low (n+5) w) (low (n+5) x)=andB (low (n+5) w) (low (n+5) y).
Proof.
 move=> Eq w F.
 have S:forall b,n+5=size (low (n+5) b) by move=> b;rewrite size_low.
 rewrite -(cat_low_high (S w)) -(cat_low_high (S x)) -(cat_low_high (S y)).
 rewrite !(RFJointWBMatch.andB_cat n _ _ _ _ (size_low _ _) (size_low _ _)) F !(low_low _ (leq_addr 5 n)) Eq;
   try by rewrite size_low.
 by rewrite !(clear 5 _ (size_high _ _)).
Qed.
Lemma strengthen n d x y:
 n+5+d=64 -> size x=64 -> size y=64 ->
 low n x=low n y -> high d x=high d y ->
 forall w, high 5 (low (n+5) w)=zeros 5 ->
 low 64 (andB w x)=low 64 (andB w y).
Proof.
 move=> Width A B L H w Field.
 have K:=low_size x. rewrite A in K.
 have J:=low_size y. rewrite B in J.
 rewrite !DecoderMaskProjection.DecoderMaskProjection.low_andB K J.
 have S:n+5+d=size (low 64 w) by rewrite size_low.
 have Left:n+5+d=size x by rewrite A.
 have Right:n+5+d=size y by rewrite B.
 rewrite -(cat_low_high S) -(cat_low_high Left) -(cat_low_high Right).
 rewrite !(RFJointWBMatch.andB_cat (n+5) _ _ _ _ (size_low _ _) (size_low _ _)) H;try by rewrite size_low.
 have Le:n+5<=64 by rewrite -Width leq_addr.
 by rewrite (low_low _ Le) (low_field _ _ _ L w Field).
Qed.
Print Assumptions strengthen.
End RFJointHintMask.
