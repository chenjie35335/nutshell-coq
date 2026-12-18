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
Module RFJointKindClass.
Import CSRPortPriority.CSRPortPriority RFJointDiscard RFJointKindInverse.
Definition query r:=padded 64 (mask r).
Definition literal r:=padded 64 (tag r).
Definition force_zero r:=
 (size (query r)==64) && (extract 1 0 (query r)==ones 2) &&
 if extract 1 0 (literal r)==ones 2 then
   (extract 11 7 (query r)==ones 5) && (extract 11 7 (literal r)==zeros 5)
 else RFJointWBEvaluate.evaluate (query r) (literal r) RFJointWBTable.bottom RFJointWBTable.table==Some (from_nat 4 0).
Lemma classified:
 size (filter (fun r=>writing r && force_zero r) CSRPortDecoderTable.CSRPortDecoderTable.aKind) = 10.
Proof. vm_compute;reflexivity. Qed.
Theorem zero word r : matched word r -> force_zero r -> discarded word.
Proof.
 move=> Match /andP[/andP[/eqP Size /eqP Low] Rest].
 change (literal r=low 64 (andB word (query r))) in Match.
 have L:=DecoderMaskExtract.fitted_masked_match_field 1 0 64 word (query r) (literal r) Logic.eq_refl Low Match.
 case E:(extract 1 0 (literal r)==ones 2) in Rest.
 - have /andP[/eqP High /eqP Zero]:=Rest.
   left. split;first by rewrite L (eqP E).
   by rewrite (DecoderMaskExtract.fitted_masked_match_field 11 7 64 word (query r) (literal r) Logic.eq_refl High Match) Zero.
 - right. split.
   + rewrite L. exact (elimF eqP E).
   + exists (query r),(literal r). exact (conj Size (conj Match (eqP Rest))).
Qed.
Print Assumptions zero.
End RFJointKindClass.
