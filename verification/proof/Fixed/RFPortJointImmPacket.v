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

From NutProof Require ValueFlowCertificates ImmediatePayloadNodeSemantics.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate.
From NutFixed Require CSRPortDecoderPaths CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortOwnerFlow.
From NutFixed Require Import RFPortCSRInputs RFPortCSRRight.
Module RFJointImmPacket.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths RFCSRFormat RFCSRInputs.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem packet p : Store.acc (kind p) s=from_nat 4 4 ->
 extract 1 0 (Store.acc (word p) s)=[::true;true] ->
 decoded SrcKind p s=[::true] /\ decoded RfSrc p s=zeros 5 /\
 decoded Immediate p s=sext 52 (extract 31 20 (instruction (decoded Instruction p s))).
Proof.
 move=> Kind Code.
 have [K Z]:=RFCSRImmediate.fields snap p Kind.
 have I:=RFCSRImmediate.immediate snap p Kind Code.
 have A:=path_value snap _ _ _ _ (rkind p).
 have B:=path_value snap _ _ _ _ (rsource p).
 have D:=path_value snap _ _ _ _ (rimm p).
 rewrite K in A. rewrite Z in B. rewrite I in D.
 rewrite (word_value snap p).
 unfold decoded, fitted. unfold entry in A,B,D.
 rewrite A B D. split; first reflexivity. split; first reflexivity.
 rewrite projection CSRRead.T.fit_idempotent.
 apply CSRRead.T.fit_at_width. by rewrite size_sext size_extract.
Qed.
End Runtime.
Print Assumptions packet.
End RFJointImmPacket.
