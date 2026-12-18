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
From NutFixed Require RFPortForwardQueueRead RFPortForwardQueuePush CSRPortDecoderFault.
From NutFixed Require Import RFPortLoadHistoryPattern RFPortLoadHistoryDecode.
From NutFixed Require Import RFPortJointCompressedRFSelector RFPortJointCompressedRFBus RFPortJointWBPrime RFPortJointCompressedRoute RFPortJointCompressedRFTable RFPortJointCompressedRFArms RFPortJointCompressedBytes RFPortJointWBEvaluate.
Module RFJointCompressedSrc.
Import RFPortForwardQueueRead.RFPortForwardQueueRead RFPortForwardQueuePush.RFPortForwardQueuePush RFLoadPattern.
Module T:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition code (sp:bool):=if sp then 9 else 6.
Definition address (sp:bool) b:=if sp then from_nat 5 2 else extract 9 7 b++[::true;false].
Lemma test sp:let op:=RFJointCompressedBytes.key sp in RFJointWBEvaluate.evaluate (mask_for op) (RFLoadPattern.code op)
 RFJointCompressedRFTable.bottom RFJointCompressedRFTable.table=Some (from_nat 4 (code sp)).
Proof. destruct sp;vm_compute;reflexivity. Qed.
Lemma row sp:List.In (code sp) RFJointCompressedRFSelector.allowed.
Proof. destruct sp;vm_compute;tauto. Qed.
Lemma trim sp s:C.fit (Fuint 5) (C.fit (Fuint 5) (RFJointCompressedRFArms.payload s (code sp)))=
 address sp (low 32 (Store.acc 83858%num s)).
Proof.
 rewrite T.fit_idempotent. destruct sp;first reflexivity.
 change (C.fit (Fuint 5) (extract 9 7 (Store.acc 83858%num s)++[::true;false])=
         extract 9 7 (low 32 (Store.acc 83858%num s))++[::true;false]).
 rewrite T.fit_at_width;last by rewrite size_cat size_extract.
 by rewrite /extract (low_low _ (Logic.eq_refl true:10<=32)).
Qed.
Theorem fields {choices phase states st te} (snap:S.snapshot choices phase states st te) sp :
 let op:=RFJointCompressedBytes.key sp in let s:=C.current_values st in
 RFLoadPattern.pattern op (Store.acc 83858%num s) ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true s ->
 decoded Kind1 true s=[::false] /\ decoded Src1 true s=address sp (low 32 (Store.acc 83858%num s)).
Proof.
 move=> op s Pat Clear.
 have [Tag _]:=RFLoadDecode.overrides snap true op Pat Clear.
 have Ctrl:=RFJointCompressedRFTable.selected snap _ _ _ (RFJointCompressedBytes.size64 sp) Pat (test sp).
 have A:=RFJointCompressedRFArms.actual snap (code sp) (row sp) Ctrl.
 have [K I]:=RFJointCompressedRoute.packet snap true sp Tag (RFJointCompressedBytes.pair sp _ Pat).
 change (Store.acc 3349%num s=[::false]) in K.
 change (Store.acc 3345%num s=C.fit (Fuint 5) (Store.acc 85737%num s)) in I.
 change (C.fit (Fuint 1) (Store.acc 3349%num s)=[::false] /\
    C.fit (Fuint 5) (Store.acc 3345%num s)=address sp (low 32 (Store.acc 83858%num s))).
 rewrite K I A. split;first reflexivity. exact (trim _ _).
Qed.
Print Assumptions fields.
End RFJointCompressedSrc.
