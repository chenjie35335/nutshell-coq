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
From NutFixed Require Import RFPortJointWBKind RFPortJointCMKind.
From NutFixed Require Import RFPortJointCRightTable RFPortJointCompressedRFTable RFPortJointWBEvaluate.
Module RFJointCMSelectors.
Import RFJointWBKind.
Import RFJointSignature RFJointSignatureMask RFJointWBMatch RFJointCMKind.
Definition cmove (out:VarOrder.T):=out==54941%num.
Definition base out:=if cmove out then 5 else 2.
Definition rhs out:=if cmove out then 0 else 5.
Definition valid k:=if sink k \in outputs then
 (RFJointWBPriority.evaluate (query k) (hi (gate k)) (lo (gate k)) (bad (gate k)) (target k) RFJointCompressedRFTable.bottom RFJointCompressedRFTable.table==Some (from_nat 4 (base (sink k)))) &&
 (RFJointWBPriority.evaluate (query k) (hi (gate k)) (lo (gate k)) (bad (gate k)) (target k) RFJointCRightTable.bottom RFJointCRightTable.table==Some (from_nat 3 (rhs (sink k)))) else true.
Lemma coverage : all valid columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque columns outputs.
Section Runtime.
Context {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem tags k :
 List.In k columns -> sink k \in outputs ->
 pattern k (low 32 (Store.acc 83858%num s)) ->
 extract (hi (gate k)) (lo (gate k)) (low 32 (Store.acc 83858%num s))<>bad (gate k) ->
 Store.acc 85831%num s=from_nat 4 (base (sink k)) /\ Store.acc 85800%num s=from_nat 3 (rhs (sink k)).
Proof.
 move=> K In /eqP H Ex.
 have Pair:=N.all_list_member _ _ _ _ coverage K. rewrite /valid In in Pair.
 have /andP[/eqP A /eqP B]:=Pair.
 have Size:=eqP (N.all_list_member _ _ _ _ sizes K).
 have Len:size (query k)=64 by rewrite /query size_zext Size.
 have Bound:hi (gate k)<64.
 { have Bd:=bound (gate k). rewrite addn1 in Bd. exact (leq_trans Bd (Logic.eq_refl true:32<=64)). }
 have Away:extract (hi (gate k)) (lo (gate k)) (Store.acc 83858%num s)<>bad (gate k).
 { unfold extract in Ex |- *. by rewrite (low_low _ (bound _)) in Ex. }
 split.
 - rewrite -RFJointCompressedRFTable.output.
   refine (RFJointWBPriority.priority _ _ _ _ Len choices phase _ te 83858%num RFJointCompressedRFTable.bottom
    (CheckerRows.CheckerRows.wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires true))
    Bound Away RFJointCompressedRFTable.table _ _ _ (lift _ _ _ Size H) A).
   move=> d e M. exact (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (RFJointCompressedRFTable.member _ M)).
 - rewrite -RFJointCRightTable.output.
   refine (RFJointWBPriority.priority _ _ _ _ Len choices phase _ te 83858%num RFJointCRightTable.bottom
    (CheckerRows.CheckerRows.wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires true))
    Bound Away RFJointCRightTable.table _ _ _ (lift _ _ _ Size H) B).
   move=> d e M. exact (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (RFJointCRightTable.member _ M)).
Qed.
End Runtime.
Print Assumptions tags.
End RFJointCMSelectors.
