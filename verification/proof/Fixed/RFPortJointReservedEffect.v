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
From NutFixed Require Import RFPortJointKindClass RFPortJointReservedPatterns RFPortJointWBSkip RFPortJointWBEncoding RFPortJointTicket.
Module RFJointReservedEffect.
Import RFJointKindClass RFJointKindInverse CSRPortPriority.CSRPortPriority.
Definition fixes r h l bs:=(extract h l (query r)==ones (h-l+1)) && (extract h l (literal r)==bs).
Definition stack r:=fixes r 1 0 (zeros 2) && fixes r 15 13 (zeros 3).
Definition upper r:=fixes r 1 0 [::true;false] && fixes r 15 13 [::true;true;false].
Definition covers r:=stack r || upper r.
Lemma field word r h l bs:
 h<64 -> matched word r -> fixes r h l bs -> extract h l word=bs.
Proof.
 move=> B M /andP[/eqP Q /eqP L].
 change (literal r=low 64 (andB word (query r))) in M.
 rewrite -L. exact (DecoderMaskExtract.fitted_masked_match_field h l 64 word (query r) (literal r) B Q M).
Qed.
Definition code:=RFJointWBSkip.answer RFJointReservedPatterns.upper.
Lemma answer:code=Some (from_nat 4 2) \/ code=Some (from_nat 4 4).
Proof. vm_compute;first [left;reflexivity|right;reflexivity]. Qed.
Local Opaque code.
Theorem selected {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let b:=Store.acc 83858%num (C.current_values st) in
 extract 1 0 b=[::true;false] -> extract 15 13 b=[::true;true;false] -> extract 11 7 b=zeros 5 ->
 RFJointWBEncoding.decoded RFJointTicket.Full (C.current_values st).
Proof.
 move=> b A B D.
 have pat:=RFJointReservedPatterns.upper_ok _ A B.
 have away:extract 11 7 (low 32 b)<>from_nat 5 2.
 { rewrite (RFJointWBEncoding.field _ 11 7 Logic.eq_refl) D. discriminate. }
 unfold RFJointWBEncoding.decoded. case:(ForwardNodes.CSRRead.enabled _ _);last reflexivity.
 have Step:=RFJointWBSkip.selected snap RFJointReservedPatterns.upper.
 case:answer=> Eval.
 - exists 2. split;first by left. exact (Step _ RFJointReservedPatterns.upper_in pat away Eval).
 - exists 4. split;first by right. exact (Step _ RFJointReservedPatterns.upper_in pat away Eval).
Qed.
Print Assumptions selected.
End RFJointReservedEffect.
