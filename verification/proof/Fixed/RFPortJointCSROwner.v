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
Module RFJointCSROwner.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
(* The frontend obligations concern only the actual packet of the winning
   CSR instruction. No decoded function, read value or address is assumed. *)
Definition owners choices inputs:=
 CSRPortPlainWalk.CSRPortPlainWalk.windows choices inputs
 (fun start path _ _ _ x y=> forall e k, List.In e lanes ->
  selected e y=Some (RFJointCSRForm.output k) ->
  CSRPortAccessOwner.CSRPortAccessOwner.origin choices start path x (RFJointCSRForm.operation k)).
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
 have Origin:=Owners _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu e k Member
    ltac:(rewrite -U;exact Selected).
 have Clear:=CSRPortAccessOwner.CSRPortAccessOwner.grant _ _ _ _ _ Origin.
 unfold ProtocolRun.initial_run in Init.
 have Nonzero:=CSRPortSelectedOrigin.CSRPortSelectedOrigin.operation v wv uv (RFJointCSRForm.operation k)
    _ start p Init Exec Ev Eu Fetch Clear.
 rewrite -U in Fetch. rewrite -X in Nonzero.
 have [Warm Unit]:=RFJointCSRFrame.recovered _ _ _ _ _ _ _ _ _ _ _ _ Run Init Full Log Fetch Fire.
 exact (conj Warm (conj Unit Nonzero)).
Qed.
Print Assumptions recovered.
End RFJointCSROwner.
