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
From NutFixed Require Import RFPortJointKindInverse.
From NutFixed Require Import RFPortJointGuardLink RFPortJointNoWriter RFPortJointDestinationCode
 RFPortJointSignature RFPortJointWBEncoding RFPortJointWBWidth RFPortJointDiscard RFPortJointZeroFormat.
From NutFixed Require Import RFPortJointNoDestination RFPortJointGateForward RFPortJointGuardedWriter.
From NutFixed Require Import RFPortJointGateReject RFPortJointMisa CSRPortAlignSum CSRPortAlignTargets
 CSRPortData CSRPortParity CSRPortIRQPorts.
From NutFixed Require Import RFPortJointJumpDenied.
From NutFixed Require Import RFPortJointClassSummary RFPortJointReservedEffect FixedCSRCommon FixedCSRSelect FixedCSRPermit.
Module RFJointPermittedTag.
Import RFJointGateReject RFJointSignature FixedCSRCommon.FixedCSRCommon.
Definition tags:=[::RW;RS;RC;RWI;RSI;RCI].
Definition enabled k a f:=
 (gate k==FixedCSRSelect.FixedCSRSelect.op f) && (RFJointGuardedWriter.control a==FixedCSRPermit.FixedCSRPermit.legal f).
Definition covered k a:=
 ((gate k==65191%num) && (RFJointGuardedWriter.control a==65265%num)) || has (enabled k a) tags.
Definition guard r k:=RFJointGateForward.same_bits r k ==> all (fun a=>cell k a ==> covered k a) writes.
Definition precise r:=RFJointReservedEffect.covers r || (conditional r && all (guard r) columns).
Lemma ready:all precise RFJointClassSummary.catalog.
Proof. vm_compute;reflexivity. Qed.
Lemma instance P:has P tags -> exists f, P f.
Proof.
 unfold tags. cbn [has]. move/orP=>[A|/orP[B|/orP[D|/orP[E|/orP[F|/orP[G|X]]]]]];try discriminate;
 [exists RW|exists RS|exists RC|exists RWI|exists RSI|exists RCI];assumption.
Qed.
Local Opaque columns writes RFJointClassSummary.catalog.
Theorem exact_rows r u:List.In r RFJointClassSummary.catalog ->
 (conditional r -> RFJointJumpDenied.denied r u) ->
 RFJointReservedEffect.covers r \/
 (is_zero (Store.acc 65191%num u)=false /\ lsb (Store.acc 19147%num u)<>lsb (Store.acc 52564%num u)) \/
 exists f, is_zero (Store.acc (FixedCSRSelect.FixedCSRSelect.op f) u)=false /\
 is_zero (Store.acc (FixedCSRPermit.FixedCSRPermit.legal f) u)=true.
Proof.
 move=> In Den.
 have /orP [Hit|/andP[Use All]]:=N.all_list_member _ _ _ _ ready In;first by left.
 have [k [a [K [A [Mask [Cell [On [Off [_ P]]]]]]]]]:=Den Use.
 have /implyP H:=N.all_list_member _ _ _ _ All K.
 have /implyP I:=N.all_list_member _ _ _ _ (H Mask) A.
 right. move/orP:(I Cell)=>[/andP[/eqP Key /eqP Check]|Z].
 - left. rewrite Key in On. exact (conj On (P Check)).
 have [f /andP[/eqP Key /eqP Check]]:=instance _ Z.
 right. exists f. by rewrite -Key -Check.
Qed.
Print Assumptions exact_rows.
End RFJointPermittedTag.
