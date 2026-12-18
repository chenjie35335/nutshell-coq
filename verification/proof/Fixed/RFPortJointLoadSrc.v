From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutFixed Require Import RFPortForwardDecode RFPortCSRInputs 
 RFPortForwardQueueFields RFPortForwardSchedule.
From NutFixed Require CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderFault CSRPortDecoderOverride
 CSRPortOperands CSRPortDecode CSRPortQueueRead CSRPortQueuePush CSRPortRS1Prior.
From NutFixed Require Import CSRPortNonzero CSRPortLoggedPacket CSRPortLoggedIssue RFPortForwardHazard.
From NutFixed Require Import RFPortJointLoadBytes RFPortLoadHistoryPattern RFPortLoadHistoryDecode RFPortLoadHistoryOffset.
Module RFJointLoadSrc.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Import RFPortForwardQueueRead.RFPortForwardQueueRead RFPortForwardQueuePush.RFPortForwardQueuePush.
Lemma trim b : C.fit (Fuint 5) (extract 19 15 b)=extract 19 15 (low 32 b).
Proof.
 have W:size (extract 19 15 b)=5 by rewrite size_extract.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W).
 by rewrite /extract (low_low b (Logic.eq_refl true:20<=32)).
Qed.
Theorem fields {choices phase states st te} (snap:S.snapshot choices phase states st te) op :
 let s:=C.current_values st in
 RFLoadPattern.pattern op (Store.acc 83858%num s) ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true s -> 4<=RFLoadOffset.idx op ->
 decoded Kind1 true s=[::false] /\ decoded Src1 true s=extract 19 15 (low 32 (Store.acc 83858%num s)).
Proof.
 move=> s Pat Clear Normal.
 have [Tag _]:=RFLoadDecode.overrides snap true op Pat Clear.
 have [K I]:=RFForwardDecode.packet snap true Tag (RFJointLoadBytes.low_pair op _ Normal Pat).
 change (Store.acc 3349%num s=[::false]) in K.
 change (Store.acc 3345%num s=extract 19 15 (Store.acc 83858%num s)) in I.
 change (C.fit (Fuint 1) (Store.acc 3349%num s)=[::false] /\
    C.fit (Fuint 5) (Store.acc 3345%num s)=extract 19 15 (low 32 (Store.acc 83858%num s))).
 rewrite K I. split;first reflexivity. exact (trim _).
Qed.
Print Assumptions fields.
End RFJointLoadSrc.
