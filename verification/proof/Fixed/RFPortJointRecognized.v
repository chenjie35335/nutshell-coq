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
Module RFJointRecognized.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointTicket RFJointDestination RFJointSignatureOne.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Definition fronts u x older :=
 if rd u (RFJointDestinationISA.format u)==0 then RFJointWBResolution.dropped x older else
 RFJointWBChoice.free x /\
 forall issue f pkt n src,RFJointPCOrigin.packet older issue f pkt n src ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt.
Lemma controls choices start xs states u w x older :
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> fronts u x older -> RFJointWBResolution.controls u x older.
Proof.
 move=> Log Live. unfold fronts,RFJointWBResolution.controls.
 case:eqP=>[Zero|NZ];first by move=> H.
 move=> [Free Clear] issue f pkt n src Origin.
 have Normal:=Clear _ _ _ _ _ Origin.
 have Word:=RFJointWBSource.matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live NZ Origin.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [_ [Push _]]:=Origin.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt u.
 exact (RFJointWBChoice.enabled (RFStorage.snapshot uv) snap x NZ Word Free Normal).
Qed.
Section Coverage.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T * seq bits)) (req:RFJoint.rule).
Definition command :=
 forall start xs states u w x older rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 fronts u x older /\
 forall lane row,List.In lane lanes -> index lane=rd u (RFJointDestinationISA.format u) ->
    writer u=Some row -> selected lane u=Some (row_data row) -> wrote (index lane) w=true ->
    req lane u w (x::older).
Theorem single:command -> RFJointDispatch.single choices inputs req.
Proof.
 move=> Source. apply RFJointWBDispatch.single.
 move=> start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [Ctl Use]:=Source _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exact (conj (controls _ _ _ _ _ _ _ _ Log Valid Ctl) Use).
Qed.
End Coverage.
Print Assumptions single.
End RFJointRecognized.
