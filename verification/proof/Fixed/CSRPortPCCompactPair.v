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
Module CSRPortPCCompactPair.
Import CSRRead RFJointImmediate RFJointFormatRef CSRPortPCCompactBits.CSRPortPCCompactBits
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Theorem pair {choices phase states state te} (snap:S.snapshot choices phase states state te)
 {phase2 states2 state2 te2} (wb:S.snapshot choices phase2 states2 state2 te2) v:
 let x:=C.current_values state in let s:=C.current_values state2 in
 let b:=Store.acc 83858%num x in
 arm_at s 64 (node v) ->Store.acc 19145%num s=low 32 b ->
 extract 1 0 b=[::true;false] ->
 Store.acc 85546%num x=CSRPortPCCompactPath.CSRPortPCCompactPath.value (branch v) ->
 Store.acc 52564%num s=decoded Immediate true x.
Proof.
 move=> x s b Pick Word Bits Kind.
 have A:=reference wb v x b Pick Word.
 have [B J0]:=CSRPortPCBitsCompactDut.CSRPortPCBitsCompactDut.values snap true.
 have H:RFJointBits.good te x (CSRPortPCCompactPath.CSRPortPCCompactPath.target (branch v)) 64 (offset v x b).
 { unfold offset. case:(branch v); [exact B|exact J0]. }
 have [_ [Eq Sz]]:=H.
 have D:=path_value snap _ _ _ _ (RFCSRInputs.rimm true).
 unfold CSRPortDecoderPaths.CSRPortDecoderPaths.entry in D.
 change (Store.acc (inputA Immediate) x=C.fit (Fuint 64) (Store.acc 85368%num x)) in D.
 change (Store.acc 52564%num s=C.fit (Fuint 64) (Store.acc (inputA Immediate) x)).
 have R:=CSRPortPCCompactPath.CSRPortPCCompactPath.port snap _ true Bits Kind.
 unfold x in A,Eq,D |- *.
 by rewrite A D T.fit_idempotent R Eq -T.fit_uint_low T.fit_idempotent (T.fit_at_width _ _ Sz).
Qed.
Print Assumptions pair.
End CSRPortPCCompactPair.
