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
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import CSRPortHistoryExtras RFPortJointWBChoice RFPortJointPCOrigin RFPortJointWBSource
 RFPortJointWBDispatch CSRPortDecoderFault RFPortCSRHistory.
From NutFixed Require Import RFPortJointRecognized RFPortJointImmediateTags RFPortJointImmediateProof RFPortJointLoadPolicy RFPortJointWide.
From NutFixed Require Import RFPortJointJumpOutput RFPortJointJumpProof RFPortJointJumpKind RFPortJointImmediateOps CSRPortPCFuture.
From NutFixed Require Import RFPortJointUOpProof RFPortJointUOpKind.
Module RFJointJumpLift.
Local Opaque lo_module_0_stmts.
Definition dispatch :RFJoint.rule := fun e u w past=>exists out,selected e u=Some out /\ (out \in RFJointJumpKind.outputs \/ out \in RFJointUOpKind.outputs).
Theorem reduce base loads csr effects choices inputs result:
 generated_lo_run choices inputs=Some result ->
 CSRPortPCFuture.CSRPortPCFuture.source choices inputs ->
 RFJointRecognized.command choices inputs
  (RFJointLoadPolicy.combined (RFJoint.union (RFJoint.union base dispatch) RFJointImmediateOps.rules) loads csr effects) ->
 RFJointRecognized.command choices inputs
  (RFJointLoadPolicy.combined (RFJoint.union (RFJoint.union base RFJointJumpOutput.accepts) RFJointImmediateOps.rules) loads csr effects).
Proof.
 move=> Run PC Route start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [Front Cases]:=Route _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 split;first exact Front.
 move=> lane row In Id Writer Select Hit Mode Earlier.
 have Case:=Cases lane row In Id Writer Select Hit Mode Earlier.
 case:Case=>[[[Base|Jump]|Immediate]|Other];[by left;left;left| |by left;right|by right].
 have [out [Sel Allowed]]:=Jump. rewrite Select in Sel. injection Sel as E. subst out.
 have Prior:=CSRPortPCFuture.CSRPortPCFuture.prior choices inputs result Run PC start xs states u w (x::older) tail Init Seq Log (or_intror (negbT Valid)).
 case:Allowed=>Allowed.
 - left. left. right. exact (RFJointJumpProof.actual _ _ _ _ _ _ _ _ _ _ _ Init Log Valid Fire Own Front In Id Writer Select Hit Allowed Prior).
 - left. right. exact (RFJointUOpProof.actual _ _ _ _ _ _ _ _ _ _ _ Init Log Valid Fire Own Front In Id Writer Select Hit Allowed Prior).
Qed.
Print Assumptions reduce.
End RFJointJumpLift.
