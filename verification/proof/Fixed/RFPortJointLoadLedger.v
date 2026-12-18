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
From NutFixed Require Import RFPortJointQueueReset RFPortJointLoadPulse MemoryQueueRunHistory.
Module RFJointLoadLedger.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointLoadPulse.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
(* Only the response and retirement events enter the ledger. No RAM,
   generated FIFO control or checker output is read. Oldest edge resets. *)
Fixpoint buffered (stores:seq Store.t) :=
 match stores with
 | [::] => false
 | x::past => if size past==0 then false
              else RFJointPipeHistory.occupied (buffered past) (response x) (release x)
 end.
Section Execution.
Variable choices:F.invalid_choices.
Variable init:C.sample.
Variable start:C.circuit_state.
Variable inputs:seq (VarOrder.T*seq bits).
Variable result:C.execution.
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem current xs states s past rest :
 samples inputs=xs++rest ->
 logged choices start xs states (s::past) ->
 full s=buffered past.
Proof.
 revert xs states s rest. induction past as [|x past IH];move=> xs states s rest Split Log.
 - have [p [prev [i [v [Earlier [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have Same:=RFJointActive.nil_log _ _ _ _ Earlier. subst prev.
   have [st [Root [_ Z]]]:=MemoryQueueRunHistory.MemoryQueueRunHistory.initialized true _ _ _ Init.
   have Carry:=MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.current_carry v true st Root.
   change (Store.acc 10996%num (lane_store v)=Store.acc 10996%num (C.next_registers st)) in Carry.
   change (Store.acc 10996%num (C.next_registers st)=[::false]) in Z.
   by rewrite /full /RFJointPipeHistory.high Eq Carry Z.
 - have [p [prev [i [v [Earlier [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   rewrite Shape -cats1 -catA in Split.
   have Low:=RFJointQueueReset.reset _ _ _ _ p prev x past (i::rest) Run Split Earlier.
   have Step:=RFJointLoadPulse.next _ _ _ Init _ _ _ _ _ Log.
   have B:=IH p prev x (i::rest) Split Earlier.
   by rewrite Step B /reset /RFJointPipeHistory.high Low RFJointPipeHistory.single.
Qed.
Theorem controls xs states s past rest :
 samples inputs=xs++rest ->
 logged choices start xs states (s::past) ->
 Store.acc 11052%num s=[::RFJointPipeCone.captured (buffered past) (response s) (release s)] /\
 Store.acc 11054%num s=[::RFJointPipeCone.drained (buffered past) (release s)].
Proof.
 move=> Split Log. have [P [Q _]]:=RFJointLoadPulse.step _ _ _ Init _ _ _ _ Log.
 rewrite -(current _ _ _ _ _ Split Log). exact (conj P Q).
Qed.
End Execution.
Print Assumptions controls.
End RFJointLoadLedger.
