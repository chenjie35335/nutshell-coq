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
From NutFixed Require Import RFPortJointThree CSRPortPlainFrame RFPortJointUnitCapture CSRPortPlainWalk CSRPortTransaction CSRPortData.
Module RFJointCSRFrame.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Theorem recovered choices inputs result start xs states u w x past rest f :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::past) ->
 CSRPortTransaction.CSRPortTransaction.fetched f u ->
 RFJointActive.fired x ->
 CSRPortData.CSRPortData.active x 76042%num=false /\
 Store.acc 8279%num w=from_nat 3 3.
Proof.
 move=> Run Init Full Log Fetched Fire.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
 have [Bound [At _]]:=CSRPortPlainWalk.CSRPortPlainWalk.timing _ _ _ _ _ _ Run Seq.
 subst u x w. unfold ProtocolRun.initial_run in Init.
 have [[_ [_ [Low [Unit _]]]] _]:=CSRPortPlainFrame.CSRPortPlainFrame.evidence v wv uv inputs result _ start p f
    Run Init Exec Bound At Ev Ew Eu Fetched.
 split.
 - by rewrite /CSRPortData.CSRPortData.active Low.
 - by rewrite (RFPortJointUnitCapture.RFPortJointUnitCapture.unit_at_wb v wv Fire) Unit.
Qed.
Print Assumptions recovered.
End RFJointCSRFrame.
