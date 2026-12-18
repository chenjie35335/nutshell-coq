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
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortJointReads RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointOperands RFPortJointCycle RFPortDivUnsigned RFPortMulMore RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDividerFormat RFPortJointUnsignedOwner RFPortDivider
 RFPortSignedOwner RFPortSignedWordOwner.
From NutFixed Require Import RFPortJointDividerRequest RFPortJointRegisterHeld.
Module RFJointDividerClock.
Import RFDivide RFJointRegisterHeld.
Section Trace.
Variable past:seq Store.t.
Definition start_event x tail:=
 is_zero (Store.acc 79738%num x)=false /\
 exists newer,past=newer++x::tail /\ List.Forall held (behead (newer++[::x])).
Inductive since:Store.t -> seq Store.t -> Prop :=
 | raised x after tail : start_event x tail -> since after (x::tail)
 | retained x after tail : since x tail -> is_zero (Store.acc 79738%num x)=true -> since after (x::tail).
Variable setup:Store.t->Prop.
Variable start:Z.
Inductive clocks:Z->Store.t->seq Store.t->Prop :=
 | align x after tail: since x tail -> setup x -> clocks start after (x::tail)
 | advance n x after tail: clocks n x tail -> controls true x -> (n<64)%Z ->
   clocks (n+1)%Z after (x::tail).
Variables (t:nat) (u w:Store.t).
Hypothesis launched:forall x tail, start_event x tail -> RFJointDividerRequest.request t u w past x tail.
Lemma captured x tail:since x tail->RFJointDividerRequest.owner t u w past x tail.
Proof.
 move=> Trace. induction Trace as [x after tail Fire|x after tail Prev IH Off].
 - apply RFJointDividerRequest.born. exact (launched _ _ Fire).
 - apply RFJointDividerRequest.keep;assumption.
Qed.
Theorem reconstruct n d older : clocks n d older ->
 RFJointDividerRequest.schedule t u w past setup start n d older.
Proof.
 move=> Trace. induction Trace as [x after tail Owner Shift|i x after tail Prev IH Step Bound].
 - apply RFJointDividerRequest.shift;last exact Shift. exact (captured _ _ Owner).
 - apply RFJointDividerRequest.iterate;assumption.
Qed.
End Trace.
Print Assumptions reconstruct.
End RFJointDividerClock.
