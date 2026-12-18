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
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require Import RFPortJointClockEX RFPortJointClockLSU RFPortJointClockPins RFPortJointLoadPartial
 RFPortLoadHistoryControl RFPortLoadReference RFPortJointBus LSUResponseTiming.
Module RFJointLoadClock.
Import ReferenceLoads.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Definition fresh s:=Store.acc 1808%num s=[::true].
Definition clear s:=is_zero (Store.acc 76496%num s)=true /\
   is_zero (Store.acc 76024%num s)=true /\ is_zero (Store.acc 76021%num s)=true.
Definition timed op d sent:=match byte_kind op with Some _=>fresh sent|None=>fresh d end.
Theorem seen choices init start xs states d sent older op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states (d::sent::older) ->
 is_zero (Store.acc 8856%num d)=false ->
 Store.acc 8367%num d=from_nat 3 1 ->
 Store.acc 80153%num d=zeros 3 ->
 Store.acc 8366%num d=RFLoadControl.tagbits op ->
 clear d -> timed op d sent.
Proof.
 move=> Init Log Fire Unit Idle Tag [PF [LD ST]].
 have [p [prev [i [v [Tail [E _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst d. have Snap:=RFStorage.snapshot v.
 have [Page [Load StoreFault]]:=RFJointClockPins.faults Snap PF LD ST.
 have Live:=RFJointClockEX.lane Snap Unit Fire.
 have [_ [SC _]]:=RFLoadControl.actual Snap op Idle Tag.
 have Normal:=RFJointClockLSU.normal Snap Idle SC Page Load StoreFault Live.
 have Kind:=RFJointLoadPartial.actual Snap op Idle Tag.
 have Exec:=RFJointBus.execution _ _ _ _ _ Tail.
 unfold timed. unfold RFLoadControl.narrow in Kind.
 case:(byte_kind op)=>[k|] in Kind |- *.
 - have [prefix [input [before [prior [_ [_ [_ Ready]]]]]]]:=
     LSUResponseTiming.LSUResponseTiming.narrow choices init start p _ _ _ _ v Init Exec Page Load StoreFault Kind Normal.
   have [q [prev0 [j [w [Past [At _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have Root:=view_root prior. rewrite (view_root w) in Root.
   unfold fresh. rewrite At. unfold lane_store in Ready |- *. rewrite (Some_inj Root).
   exact Ready.
 - exact (LSUResponseTiming.LSUResponseTiming.wide choices init start p _ _ _ _ v Init Exec Page Load StoreFault Kind Normal).
Qed.
Print Assumptions seen.
End RFJointLoadClock.
