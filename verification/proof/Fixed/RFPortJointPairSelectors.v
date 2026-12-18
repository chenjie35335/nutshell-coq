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
From NutFixed Require Import CheckerRows.
From NutFixed Require Import RFPortJointWBMatch RFPortJointWBTable RFPortJointWBExtras RFPortJointSignatureExtras RFPortJointWBPriority CSRPortDecoderTable.
From NutFixed Require Import CSRPortPriority RFPortJointWBSkip CSRPortDecoderFault CSRPortDecoderOverride CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointWBKind RFPortJointPairKind.
From NutFixed Require Import RFPortJointCRightTable RFPortJointCompressedRFTable RFPortJointWBEvaluate.
Module RFJointPairSelectors.
Import RFJointSignature RFJointSignatureMask RFJointWBMatch RFJointPairKind.
Definition valid k:=if sink k \in outputs then
 (RFJointWBEvaluate.evaluate (query k) (target k) RFJointCompressedRFTable.bottom RFJointCompressedRFTable.table==Some (from_nat 4 6)) &&
 (RFJointWBEvaluate.evaluate (query k) (target k) RFJointCRightTable.bottom RFJointCRightTable.table==Some (from_nat 3 7)) else true.
Lemma coverage : all valid columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque columns outputs.
Section Runtime.
Context {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem tags k :
 List.In k columns -> sink k \in outputs ->
 pattern k (low 32 (Store.acc 83858%num s)) ->
 Store.acc 85831%num s=from_nat 4 6 /\ Store.acc 85800%num s=from_nat 3 7.
Proof.
 move=> K In /eqP H.
 have Pair:=N.all_list_member _ _ _ _ coverage K. rewrite /valid In in Pair.
 have /andP[/eqP A /eqP B]:=Pair.
 have Size:=eqP (N.all_list_member _ _ _ _ sizes K).
 have Len:size (query k)=64 by rewrite /query size_zext Size.
 split.
 - exact (RFJointCompressedRFTable.selected snap _ _ _ Len (lift _ _ _ Size H) A).
 - exact (RFJointCRightTable.selected snap _ _ _ Len (lift _ _ _ Size H) B).
Qed.
End Runtime.
Print Assumptions tags.
End RFJointPairSelectors.
