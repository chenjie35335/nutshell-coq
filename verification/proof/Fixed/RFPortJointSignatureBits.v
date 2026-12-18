From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointField.
Module RFJointSignatureBits.
Import RFJointSignature RFJointSignatureMask.
Definition fixes k h l value :=
 (extract h l (padded (pattern_bits k)) == ones (h-l+1)) &&
 (extract h l (padded (literal k)) == value).
Definition fixed k :=
 ((gate k!=56219%num) || fixes k 6 2 (zeros 5)) &&
 ((gate k!=55658%num) || fixes k 11 7 (from_nat 5 2)).
Lemma catalog:all fixed columns.
Proof. vm_compute. reflexivity. Qed.
Local Opaque columns.
Lemma field k h l a word : h<32 -> fixes k h l a -> pattern k word -> extract h l word=a.
Proof.
 move=> Bound /andP [/eqP Mask /eqP Value] /eqP Hit.
 rewrite -Value. exact (DecoderMaskExtract.fitted_masked_match_field h l 32 word _ _ Bound Mask Hit).
Qed.
Lemma jalr k word : List.In k columns -> gate k=56219%num -> pattern k word -> extract 6 2 word=zeros 5.
Proof.
 move=> K G Hit. have /andP [Code _]:=N.all_list_member _ _ _ _ catalog K.
 rewrite G eqxx /= in Code. exact (field k 6 2 (zeros 5) word Logic.eq_refl Code Hit).
Qed.
Lemma sp k word : List.In k columns -> gate k=55658%num -> pattern k word -> extract 11 7 word=from_nat 5 2.
Proof.
 move=> K G Hit. have /andP [_ Code]:=N.all_list_member _ _ _ _ catalog K.
 rewrite G eqxx /= in Code. exact (field k 11 7 (from_nat 5 2) word Logic.eq_refl Code Hit).
Qed.
Print Assumptions jalr.
Print Assumptions sp.
End RFJointSignatureBits.
