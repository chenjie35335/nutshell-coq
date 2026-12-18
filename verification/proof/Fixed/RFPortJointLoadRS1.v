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
From NutFixed Require Import RFPortJointReadRows RFPortLoadReference.
From NutFixed Require Import RFPortJointReadSource RFPortLoadHistoryOffset RFPortJointImmFlag
 RFPortJointImmValue RFPortJointSignature.
From NutFixed Require Import RFPortJointLoadImmediate RFPortJointDestinationPick RFPortJointRS1Mux RFPortJointDestFull.
Module RFJointLoadRS1.
Import RFJointDestinationPick RFJointLoadImmediate.
Lemma normal op: 4<=RFLoadOffset.idx op ->
 pick (RFJointReadRows.gate op) None RFJointDestFull.first=Some (19,15).
Proof. destruct op;move=> H;try discriminate H;vm_compute;reflexivity. Qed.
Local Opaque RFJointDestFull.first RFJointSignature.columns.
Theorem value {choices phase states st te} (snap:S.snapshot choices phase states st te) e op :
 let s:=C.current_values st in
 selected e s=Some (ReferenceLoads.output op) -> 4<=RFLoadOffset.idx op ->
 Store.acc 26367%num s=extract 19 15 (Store.acc 19145%num s).
Proof.
 move=> s Chosen Wide. have [Live [Pulse _]]:=RFJointReadSource.source _ _ _ Chosen.
 have [One _]:=row op Wide.
 have [k [K Id]]:=RFJointLoadImmediate.find _ _ One. rewrite Id in Pulse.
 have Eq:=RFJointRS1Mux.register snap k Live K Pulse.
 by rewrite -Id (normal _ Wide) in Eq.
Qed.
Print Assumptions value.
End RFJointLoadRS1.
