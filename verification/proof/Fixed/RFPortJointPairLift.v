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
From NutFixed Require Import RFPortJointRecognized RFPortJointRegisterKind RFPortJointRegisterProof
 RFPortJointDivide RFPortJointWide RFPortJointLoadPolicy.
From NutFixed Require Import RFPortJointPairProof RFPortJointPairKind RFPortJointRegisterLift RFPortJointImmediateTags RFPortJointImmediateLift.
Module RFJointPairLift.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Definition apart out:= ~~(out \in RFJointRegisterKind.outputs) && ~~(out \in RFJointImmediateTags.outputs).
Lemma checked: all apart RFJointPairKind.outputs.
Proof. vm_compute;reflexivity. Qed.
Lemma separate out: out \in RFJointPairKind.outputs -> (out \in RFJointRegisterKind.outputs)=false /\
 (out \in RFJointImmediateTags.outputs)=false.
Proof.
 move=> H. have Facts:=elimT allP checked out H.
 have /andP[A B]:=Facts. exact (conj (negbTE A) (negbTE B)).
Qed.
Definition branch (other:RFJoint.rule):RFJoint.rule:=
 fun e u w past=>
 match selected e u,past with
 | Some out,x::older=>if out \in RFJointPairKind.outputs then True else other e u w past
 | _,_=>other e u w past
 end.
Definition nested base loads csr effects :=
 RFJointRegisterLift.branch (RFJointImmediateLift.branch (RFJointLoadPolicy.combined base loads csr effects)).
Theorem include_pairs (base:RFJoint.rule) loads csr effects choices inputs :
 (forall e u w past,RFJointRegisterLift.direct e u w past -> base e u w past) ->
 RFJointRecognized.command choices inputs (branch (nested base loads csr effects)) ->
 RFJointRecognized.command choices inputs (nested base loads csr effects).
Proof.
 move=> Embed Route start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [Front Cases]:=Route _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 split;first exact Front.
 move=> lane row In Id Writer Select Hit.
 have Case:=Cases lane row In Id Writer Select Hit.
 unfold branch in Case. rewrite Select in Case.
 case Pair:(row_data row \in RFJointPairKind.outputs) in Case;last exact Case.
 have [A B]:=separate _ Pair.
 unfold nested,RFJointRegisterLift.branch,RFJointImmediateLift.branch.
 rewrite Select A B. move=> Mode Earlier. left. apply Embed. right.
 exact (RFJointPairProof.actual _ _ _ _ _ _ _ _ _ _ _ Init Log Valid Fire Own Front In Id Writer Select Hit Pair).
Qed.
Print Assumptions include_pairs.
End RFJointPairLift.
