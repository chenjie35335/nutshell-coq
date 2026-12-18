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
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointFormatRef RFPortCSRFormat
 CSRPortPCBitsCompactDut CSRPortPCCompactBits CSRPortPCCompactPath RFPortCSRInputs
 CSRPortDecoderPaths CSRPortQueueRead CSRPortQueuePush.
From NutFixed Require Import CSRPortPCIndirectHit CSRPortPCIndirectKind CSRPortPCIndirectValue
 CSRPortDecoderFault RFPortJointImmValue RFPortCSRImmediate.
Module CSRPortPCIndirectWord.
Import CSRRead RFJointImmediate RFJointFormatRef CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Theorem pair {choices phase states state te} (snap:S.snapshot choices phase states state te)
 {phase2 states2 state2 te2} (wb:S.snapshot choices phase2 states2 state2 te2):
 let x:=C.current_values state in let s:=C.current_values state2 in
 let b:=Store.acc 83858%num x in
 enabled s 11610%num=true -> enabled s 65038%num=true ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true x ->
 Store.acc 19145%num s=low 32 b ->
 Store.acc 85433%num x=from_nat 4 4 /\ Store.acc 52564%num s=decoded Immediate true x.
Proof.
 move=> x s b Live Gate Clear Word.
 have Pattern:=CSRPortPCIndirectHit.CSRPortPCIndirectHit.lift wb b Gate Word.
 have Kind:=CSRPortPCIndirectKind.CSRPortPCIndirectKind.actual snap Clear Pattern.
 split;first exact Kind.
 have Bits:=CSRPortPCIndirectKind.CSRPortPCIndirectKind.length _ Pattern.
 have A:=CSRPortPCIndirectValue.CSRPortPCIndirectValue.actual wb Live Gate.
 have D:=path_value snap _ _ _ _ (RFCSRInputs.rimm true).
 unfold CSRPortDecoderPaths.CSRPortDecoderPaths.entry in D.
 change (Store.acc (inputA Immediate) x=C.fit (Fuint 64) (Store.acc 85368%num x)) in D.
 change (Store.acc 52564%num s=C.fit (Fuint 64) (Store.acc (inputA Immediate) x)).
 have R:Store.acc 85368%num x=sext 52 (extract 31 20 b):=RFCSRImmediate.immediate snap true Kind Bits.
 have Sz:size (sext 52 (extract 31 20 b))=64 by rewrite size_sext size_extract.
 unfold s in Word |- *.
 by rewrite A Word D T.fit_idempotent R (T.fit_at_width _ _ Sz) /RFJointImmValue.immediate /extract (low_low _ (leqnn 32)).
Qed.
Print Assumptions pair.
End CSRPortPCIndirectWord.
