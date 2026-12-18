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
From NutFixed Require Import RFPortJointWindow RFPortJointPipeCone RFPortJointPipeHistory
 RFPortJointReady RFPortLoadHistoryFire MemoryQueueOccupancyStep.
Module RFJointLoadPulse.
Import RFJointPipeCone RFJointPipeHistory.
Definition response s:=high s 1808%num && high s 13%num.
Definition release s:=RFJointReady.requested true s.
Definition full s:=high s 10996%num.
Definition reset s:=high s 10158%num.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Section Proofs.
Variable choices:F.invalid_choices.
Variable init:C.sample.
Variable start:C.circuit_state.
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Theorem step xs states s past :
 logged choices start xs states (s::past) ->
 Store.acc 11052%num s=[::captured (full s) (response s) (release s)] /\
 Store.acc 11054%num s=[::drained (full s) (release s)] /\
 exists st,C.state_at [::] states=Some st /\ Store.acc 10996%num (C.next_registers st)=
  [::if reset s then false else occupied (full s) (response s) (release s)].
Proof.
 move=> Log. have [p [prev [i [v [Earlier [Eq [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst s. have Before:=RFJointBus.execution _ _ _ _ _ Earlier.
 have [Push [Pop Next]]:=RFJointPipeHistory.actual v true init start p Init Before.
 have snap:=RFStorage.snapshot v.
 have Report:=RFLoadFire.valid snap. have Take:=proj1 (RFJointReady.actual snap true).
 have Sent: high (lane_store v) (valid true) = response (lane_store v).
 { rewrite /response /high /lane_store /valid Report.
   by case:(is_zero (Store.acc 1808%num _));case:(is_zero (Store.acc 13%num _)). }
 have Used: high (lane_store v) (ready true) = release (lane_store v).
 { by rewrite /high /lane_store /ready Take RFJointPipeHistory.single. }
 rewrite Sent Used in Push Next. rewrite Used in Pop.
 split;first exact Push. split;first exact Pop.
 exists (view_state v). exact (conj (view_root v) Next).
Qed.
Theorem next xs states later s past :
 logged choices start xs states (later::s::past) ->
 full later=if reset s then false else occupied (full s) (response s) (release s).
Proof.
 move=> Log. have [p [prev [i [v [Earlier [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [_ [_ [st [Root Value]]]]:=step _ _ _ _ Earlier.
 have Carry:=MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v true st Root.
 change (Store.acc 10996%num (lane_store v)=Store.acc 10996%num (C.next_registers st)) in Carry.
 by rewrite /full /high Eq Carry Value RFJointPipeHistory.single.
Qed.
End Proofs.
Print Assumptions step.
Print Assumptions next.
End RFJointLoadPulse.
