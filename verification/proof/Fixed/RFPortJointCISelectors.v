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
From NutFixed Require Import RFPortJointWBKind RFPortJointCIKind.
From NutFixed Require Import RFPortJointCompressedTable RFPortJointCompressedRFTable RFPortJointWBEvaluate.
Module RFJointCISelectors.
Import RFJointSignature RFJointSignatureMask RFJointWBMatch RFJointCIKind.
Definition sign (out:VarOrder.T):=out==52557%num.
Definition base (out:VarOrder.T):=if out==56099%num then 0 else if (out==52557%num)||(out==55517%num) then 2 else 6.
Definition imm out:=if sign out then 12 else 10.
Definition valid k:=if sink k \in outputs then
 (RFJointWBEvaluate.evaluate (query k) (target k) RFJointCompressedRFTable.bottom RFJointCompressedRFTable.table==Some (from_nat 4 (base (sink k)))) &&
 (RFJointWBEvaluate.evaluate (query k) (target k) RFJointCompressedTable.bottom RFJointCompressedTable.table==Some (from_nat 5 (imm (sink k)))) else true.
Lemma coverage : all valid columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque columns outputs.
Section Runtime.
Context {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem tags k :
 List.In k columns -> sink k \in outputs ->
 pattern k (low 32 (Store.acc 83858%num s)) ->
 Store.acc 85831%num s=from_nat 4 (base (sink k)) /\ Store.acc 85546%num s=from_nat 5 (imm (sink k)).
Proof.
 move=> K In /eqP H.
 have Pair:=N.all_list_member _ _ _ _ coverage K. rewrite /valid In in Pair.
 have /andP[/eqP A /eqP B]:=Pair.
 have Size:=eqP (N.all_list_member _ _ _ _ sizes K).
 have Len:size (query k)=64 by rewrite /query size_zext Size.
 split.
 - exact (RFJointCompressedRFTable.selected snap _ _ _ Len (lift _ _ _ Size H) A).
 - exact (RFJointCompressedTable.selected snap _ _ _ Len (lift _ _ _ Size H) B).
Qed.
End Runtime.
Print Assumptions tags.
End RFJointCISelectors.
