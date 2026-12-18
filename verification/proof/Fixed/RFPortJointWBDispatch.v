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
Module RFJointWBDispatch.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointTicket RFJointDestination RFJointSignatureOne.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Section Coverage.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T * seq bits)) (req:RFJoint.rule).
Definition command :=
 forall start xs states u w x older rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 RFJointWBResolution.controls u x older /\
 forall lane row,List.In lane lanes -> index lane=rd u (RFJointDestinationISA.format u) ->
    writer u=Some row -> selected lane u=Some (row_data row) -> wrote (index lane) w=true ->
    req lane u w (x::older).
Theorem single:command -> RFJointDispatch.single choices inputs req.
Proof.
 move=> Source. apply RFJointSignaturePort.single.
 move=> start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [Ctl Use]:=Source _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists (RFJointDestinationISA.format u). split.
 - have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   subst u. exact (RFJointDestinationISA.from_instruction (RFStorage.snapshot uv)).
 - split;last exact Use.
   exact (RFJointWBResolution.resolve choices inputs start xs states u w x older Init Log Valid Ctl).
Qed.
End Coverage.
Print Assumptions single.
End RFJointWBDispatch.
