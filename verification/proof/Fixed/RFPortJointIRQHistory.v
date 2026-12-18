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
From NutFixed Require Import RFPortJointThree CSRPortAllPrior CSRPortIRQMachineHistory
 CSRPortIRQMachineEvidence CSRPortPhysical CSRPortIRQPolicy CSRPortData.
Module RFJointIRQHistory.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Definition machine x :=
 CSRPortIRQPolicy.CSRPortIRQPolicy.machine (CSRPortData.CSRPortData.read x 76585%num) /\
 CSRPortIRQPolicy.CSRPortIRQPolicy.machine (CSRPortData.CSRPortData.read x 76587%num).
Theorem actual effects choices inputs result start xs states u w x older rest :
 generated_lo_run choices inputs=Some result ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointCycle.all_before effects (w::x::older) ->
 CSRPortData.CSRPortData.active x 76042%num=false -> machine x.
Proof.
 move=> Run Rules Init Seq Log Prior Warm.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Full [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
 have Link:=CSRPortAllPrior.CSRPortAllPrior.live choices effects inputs result CSRPortPhysical.CSRPortPhysical.RSie
    start p a b (c::rest) prev s0 s1 _ Run Rules Init Full Exec Ev Ew Tail Prior.
 unfold ProtocolRun.initial_run in Init.
 have Source:=CSRPortIRQMachineHistory.CSRPortIRQMachineHistory.actual v wv uv _ start p Init Exec Ev Ew Eu.
 rewrite X. exact (CSRPortIRQMachineEvidence.CSRPortIRQMachineEvidence.shaped v wv uv Link Eu ltac:(rewrite -X;exact Warm) Source).
Qed.
Print Assumptions actual.
End RFJointIRQHistory.
