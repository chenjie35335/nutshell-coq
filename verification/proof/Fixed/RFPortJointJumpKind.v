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
From NutFixed Require Import RFPortJointWBKind RFPortJointSignatureBits.
Module RFJointJumpKind.
Import RFJointSignature.
Definition outputs:=[::56232%num;65185%num;65334%num].
Definition wide (out:VarOrder.T):=out!=56232%num.
Definition pattern_ok k:=if sink k \in outputs then RFJointSignatureBits.fixes k 1 0 [::wide (sink k);true] else true.
Lemma encoding:all pattern_ok columns.
Proof. vm_compute;reflexivity. Qed.
End RFJointJumpKind.
