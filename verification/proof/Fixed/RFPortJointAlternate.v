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
From NutFixed Require Import RFPortJointWBTarget RFPortJointWBEncoding RFPortJointWBSource
 RFPortJointSignaturePort RFPortJointDestinationISA RFPortJointWBEnable RFPortJointWBPins
 RFPortJointWBArms RFPortJointWBBus  RFPortCSRHistory CSRPortHistoryExtras RFPortJointPCOrigin ForwardNodes.
From NutFixed Require Import RFPortJointRecognized RFPortJointWBResolution RFPortJointDiscard.
Module RFJointAlternate.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointTicket RFJointDestination RFJointSignatureOne.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Definition handled x past:=RFJointWBResolution.dropped x past \/
 exists issue f pkt n src,RFJointPCOrigin.packet past issue f pkt n src /\
 RFJointDiscard.discarded (Store.acc 83858%num pkt).
Definition fronts u x past:=
 if rd u (RFJointDestinationISA.format u)==0 then handled x past
 else RFJointRecognized.fronts u x past.
Lemma ordinary u x past lane:
 List.In lane lanes -> index lane=rd u (RFJointDestinationISA.format u) ->
 fronts u x past -> RFJointRecognized.fronts u x past.
Proof.
 move=> In Id. have NZ:rd u (RFJointDestinationISA.format u)<>0 by rewrite -Id;exact (RFJointTicket.nonzero lane In).
 by rewrite /fronts (introF eqP NZ).
Qed.
Lemma no_effect choices start xs states x past :
 logged choices start xs states (x::past) -> handled x past -> write_target x=0.
Proof.
 move=> Log [Base|[issue [f [pkt [n [src [Packet Skip]]]]]]].
 - exact (RFJointWBResolution.no_effect _ _ _ _ _ _ Log Base).
 rewrite (RFJointWBTarget.actual _ _ _ _ _ _ _ _ _ _ _ Log Packet) /RFJointWBTarget.target.
 case:(RFJointWBTarget.commit _ _);last reflexivity.
 have [r [prev [k [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [_ [Push _]]:=Packet.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt. by rewrite /RFJointWBTarget.actual_rd (RFJointDiscard.actual snap Skip).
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
 move=> Source. apply RFJointSignaturePort.single.
 move=> start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [Front Use]:=Source _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists (RFJointDestinationISA.format u). split.
 - have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   subst u. exact (RFJointDestinationISA.from_instruction (RFStorage.snapshot uv)).
 split;last exact Use.
 unfold fronts in Front. case:eqP=>[Zero|NZ] in Front |- *.
 - rewrite Zero.
   have [p [s1 [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [q [s0 [j [wv [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   exact (no_effect _ _ _ _ _ _ Mid Front).
 - exact (RFJointWBResolution.resolve choices inputs start xs states u w x older Init Log Valid
      (RFJointRecognized.controls _ _ _ _ _ _ _ _ Log Valid Front)).
Qed.
End Coverage.
Print Assumptions single.
End RFJointAlternate.
