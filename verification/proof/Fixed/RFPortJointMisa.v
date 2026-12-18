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
From NutFixed Require Import RFPortJointWindow RFPortJointMode CSRPortMisaHistory CSRPortIRQPorts.
Module RFJointMisa.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Theorem retained choices inputs result start xs states u w past rest :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::past) ->
 Store.acc 20533%num u=CSRPortIRQPorts.CSRPortIRQPorts.misa_reset.
Proof.
 move=> Run Init Seq Log.
 have [p [prev [i [v [Earlier [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Hi:=RFJointMode.startup _ _ _ Run. rewrite Seq Shape -cats1 -catA in Hi.
 have Before:=RFJointBus.execution _ _ _ _ _ Earlier.
 have SomePast:=RFJointBus.samples _ _ _ _ _ _ Earlier.
 destruct p as [|first tail]; first exact (False_rect _ (SomePast Logic.eq_refl)).
 unfold ProtocolRun.initial_run in Init.
 have Saved:=CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first tail _ Init Hi Before.
 have Read:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved Eval) _ (view_root v).
 rewrite Eq. exact Read.
Qed.
Print Assumptions retained.
End RFJointMisa.
