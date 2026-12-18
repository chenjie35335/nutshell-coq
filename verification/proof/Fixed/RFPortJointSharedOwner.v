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
From NutFixed Require Import RFPortJointThree RFPortJointCSRFrame RFPortJointCSRForm CSRPortOwnedOperation CSRPortSelectedOrigin CSRPortAccessOwner CSRPortPlainWalk CSRPortTransaction CSRPortData.
From NutFixed Require Import CSRPortEventRequests CSRPortEventOwnership CSRPortOpcode.
Module RFJointSharedOwner.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Definition owners choices inputs:=
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
 (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Theorem recovered choices inputs result start xs states u w x past rest e k :
 generated_lo_run choices inputs=Some result ->
 owners choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::past) ->
 List.In e lanes ->
 selected e u=Some (RFJointCSRForm.output k) ->
 RFJointActive.fired x ->
 CSRPortData.CSRPortData.active x 76042%num=false /\
 Store.acc 8279%num w=from_nat 3 3 /\ Store.acc 8366%num x<>zeros 7.
Proof.
 move=> Run Owners Init Full Log Member Selected Fire.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
 have Fetch:=RFJointCSRForm.fetched k e (lane_store uv)
   (CSRPortOwnedOperation.CSRPortOwnedOperation.operands uv Eu) ltac:(rewrite -U;exact Selected).
 have Forms:=CSRPortEventOwnership.CSRPortEventOwnership.derive _ _ Owners.
 have [_ Actual]:=Forms _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 have Code:=Actual _ Fetch.
 have Nonzero:Store.acc 8366%num (lane_store v)<>zeros 7.
 { rewrite Code. by destruct k. }
 unfold ProtocolRun.initial_run in Init.
 rewrite -U in Fetch. rewrite -X in Nonzero.
 have [Warm Unit]:=RFJointCSRFrame.recovered _ _ _ _ _ _ _ _ _ _ _ _ Run Init Full Log Fetch Fire.
 exact (conj Warm (conj Unit Nonzero)).
Qed.
Print Assumptions recovered.
End RFJointSharedOwner.
