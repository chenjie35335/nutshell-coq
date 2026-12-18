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
From NutFixed Require Import RFPortShift RFPortCompare RFPortJointMultiply.
From NutFixed Require Import RFPortJointDynamic RFPortJointMixed RFPortJointWordReads RFPortJointRegister
 RFPortJointImmOwner RFPortALUWord RFPortJointRouted.
From NutFixed Require Import RFPortJointCompressed RFPortJointLiteral RFPortJointFormat RFPortJointCSKind RFPortJointCSTags RFPortJointCSBytes RFPortJointCSPorts RFPortLink.
From NutFixed Require Import RFPortJointCIWitness.
Module RFJointCSWitness.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Import RFJointCSTags.
Definition operation u out fn a fmt:= RFJointCIWitness.operation u out fn a fmt \/
 (out=55970%num /\ fn=64 /\ a=RFJointRouted.Zero /\ fmt=RFJointFormat.UI).
Lemma witness out u:List.In out RFJointCSKind.outputs ->
 fu out=0 /\ exists a, operation u out (op out) a (RFJointCSBytes.form out) /\
 RFJointRouted.known a /\ RFJointRouted.number a u=to_nat (RFJointCSPorts.index out u).
Proof.
 unfold RFJointCSKind.outputs. move=> [<-|[<-|[<-|[<-|[]]]]];split;try reflexivity.
 - exists RFJointRouted.Stack. split.
   + left. apply (RFJointCIWitness.direct u (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 8) RFJointRouted.Stack RFJointFormat.SP4);try reflexivity.
     * do 8 right. by left.
     * exact (RFJointLiteral.stack4 u).
   + split;last reflexivity. exact I.
 - exists RFJointRouted.Stack. split.
   + left. apply (RFJointCIWitness.direct u (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 9) RFJointRouted.Stack RFJointFormat.SP);try reflexivity.
     * do 9 right. by left.
     * exact (RFJointLiteral.stack u).
   + split;last reflexivity. exact I.
 - exists (RFJointCIWitness.column 0). split.
   + left. apply (RFJointCIWitness.direct u (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 10) (RFJointCIWitness.column 0) RFJointFormat.CI);try reflexivity.
     * do 10 right. by left.
     * exact (RFJointLiteral.direct u).
   + split;last reflexivity. by left.
 - exists RFJointRouted.Zero. split;last by split.
   right. repeat split.
Qed.
Print Assumptions witness.
End RFJointCSWitness.
