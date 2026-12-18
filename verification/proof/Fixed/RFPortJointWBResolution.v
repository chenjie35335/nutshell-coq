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
Module RFJointWBResolution.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointTicket RFJointDestination RFJointSignatureOne.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Definition silent x:=is_zero (Store.acc 8363%num x) || ~~RFJointWBEnable.allowed x.
(* A physical write to x0 can pass the DUT enable. Its unsuppressed form is
   recognized from the source instruction before the IBF and selector. *)
Definition dropped x past:=silent x=true \/
 exists issue f pkt n src,
 RFJointPCOrigin.packet past issue f pkt n src /\
 RFJointWBEncoding.decoded Full pkt /\ extract 11 7 (Store.acc 83858%num pkt)=zeros 5.
Definition controls u x past:=
 if rd u (RFJointDestinationISA.format u)==0 then dropped x past else
 forall issue f pkt n src, RFJointPCOrigin.packet past issue f pkt n src ->
 RFJointWBTarget.commit x pkt=true /\ RFJointWBEncoding.decoded (RFJointDestinationISA.format u) pkt.
Lemma zero {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in RFJointWBEncoding.decoded Full s ->
 extract 11 7 (Store.acc 83858%num s)=zeros 5 -> RFJointWBTarget.actual_rd s=0.
Proof.
 move=> s. unfold RFJointWBEncoding.decoded,RFJointWBTarget.actual_rd,RFJointWBPins.rd.
 case:(ForwardNodes.CSRRead.enabled s 85479%num);last by move=> _ ->.
 move=> [k [Kind Code]] Eq.
 have A:=RFJointWBArms.actual snap k (RFJointWBEncoding.allowed _ _ Kind) Code.
 rewrite A. unfold RFJointWBEncoding.selector in Kind.
 destruct Kind as [->| ->];unfold RFJointWBArms.payload,RFJointWBBus.result,RFJointWBArms.full;by rewrite Eq.
Qed.
Lemma no_effect choices start xs states x past :
 logged choices start xs states (x::past) -> dropped x past -> write_target x=0.
Proof.
 move=> Log.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 move=> [Quiet|[issue [f [pkt [n [src [Packet [FullFmt Z]]]]]]]].
 - subst x. rewrite /write_target (RFJointWBEnable.enabled (RFStorage.snapshot v)).
   unfold silent in Quiet.
   by case:(is_zero (Store.acc 8363%num (lane_store v))) in Quiet *;case:(RFJointWBEnable.allowed (lane_store v)) in Quiet *.
 - rewrite (RFJointWBTarget.actual _ _ _ _ _ _ _ _ _ _ _ Log Packet) /RFJointWBTarget.target.
   case:(RFJointWBTarget.commit _ _);last reflexivity.
   have [_ [Push _]]:=Packet.
   have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
   subst pkt. exact (zero snap FullFmt Z).
Qed.
Lemma resolve choices inputs start xs states u w x past :
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::past) -> RFJointActive.valid u ->
 controls u x past -> write_target x=rd u (RFJointDestinationISA.format u).
Proof.
 move=> Init Log Live.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 unfold controls. case:eqP=>[-> Drop|NZ Use];first exact (no_effect _ _ _ _ _ _ Mid Drop).
 have [issue [f [pkt [n [src [Packet Eq]]]]]]:=RFJointWBSource.origin _ _ _ _ _ _ _ _ _ Init Log Live NZ.
 have [Go Dec]:=Use _ _ _ _ _ Packet.
 rewrite (RFJointWBTarget.actual _ _ _ _ _ _ _ _ _ _ _ Mid Packet) /RFJointWBTarget.target Go.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [_ [Push _]]:=Packet.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt. exact (RFJointWBEncoding.actual snap _ _ Dec Eq).
Qed.
Print Assumptions resolve.
End RFJointWBResolution.
