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
From NutFixed Require Import RFPortJointLoadLedger RFPortJointReadValid RFPortLoadHistoryBuffered RFPortLoadReference.
Module RFJointLoadWindow.
Import LoRunPrefixSamples.LoRunPrefixSamples RFJointLoadPulse RFJointLoadLedger.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
(* At a delayed response, an older pending load must retire if present.
   A retirement with no older entry consumes the live bypass instead.
   The latter is outside this delayed case. These protocol conditions
   do not inspect queue RAM, queue flags or comparison data. *)
Definition accepted packet older :=
 older<>[::] /\ response packet=true /\
 (buffered older=true -> release packet=true) /\
 (release packet=true -> buffered older=true).
Definition quiet (newer:seq Store.t):=List.Forall (fun z=>release z=false) newer.
Lemma space (a b:bool) : (a=true -> b=true) -> (b=true -> a=true) ->
 RFJointPipeCone.captured a true b=true /\ RFJointPipeHistory.occupied a true b=true.
Proof. destruct a,b;move=> P Q;try (split;reflexivity).
 - have X:=P Logic.eq_refl. discriminate.
 - have X:=Q Logic.eq_refl. discriminate.
Qed.
Lemma started (xs:seq Store.t):xs<>[::] -> (size xs==0)=false.
Proof. by case:xs=>[|x xs]. Qed.
Lemma wait_step s older : buffered older=true -> release s=false ->
 buffered (s::older)=true.
Proof.
 move=> Full Idle. have Non:(size older==0)=false.
 { by case:older Full=>[|a xs]. }
 cbn [buffered]. by rewrite Non Full Idle.
Qed.
Section Execution.
Variable choices:F.invalid_choices.
Variable init:C.sample.
Variable start:C.circuit_state.
Variable inputs:seq (VarOrder.T*seq bits).
Variable result:C.execution.
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma hold xs states newer packet older rest :
 samples inputs=xs++rest ->
 logged choices start xs states (newer++packet::older) ->
 accepted packet older -> quiet newer ->
 Store.acc 11052%num packet=[::true] /\
 RFLoadBuffered.holds newer /\ buffered (newer++packet::older)=true.
Proof.
 move=> Split Log Grant Idle.
 revert xs states rest Split Log.
 induction Idle as [|z zs Wait Others IH];move=> xs states rest Split Log.
 - have [Sent _]:=RFJointLoadLedger.controls choices init start inputs result Init Run xs states packet older rest Split Log.
   have [Prev [Fire [A B]]]:=Grant.
   have [Cap Pending]:=space _ _ A B.
   have Start:=started _ Prev.
   split;first by rewrite Sent Fire Cap.
   split;first constructor. change (buffered (packet::older)=true).
   cbn [buffered]. by rewrite Start Fire Pending.
 - have [p [prev [i [v [Before [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ z (zs++packet::older) Log.
   have Tail:samples inputs=p++i::rest by rewrite Split Shape -cats1 -catA.
   have [Written [Kept Ready]]:=IH p prev (i::rest) Tail Before.
   have [Pulse _]:=RFJointLoadLedger.controls choices init start inputs result Init Run xs states z (zs++packet::older) rest Split Log.
   split;first exact Written. split;last exact (wait_step z _ Ready Wait).
   constructor;last exact Kept.
   by rewrite Pulse Ready Wait /RFJointPipeCone.captured andbF.
Qed.
Theorem dequeue xs states u newer packet older rest e op :
 samples inputs=xs++rest ->
 logged choices start xs states (u::newer++packet::older) ->
 selected e u=Some (ReferenceLoads.output op) ->
 accepted packet older -> quiet newer ->
 Store.acc 11054%num u=[::true] /\ Store.acc 11052%num packet=[::true] /\ RFLoadBuffered.holds newer.
Proof.
 move=> Split Log Chosen Grant Idle.
 have [p [prev [i [v [Before [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Tail:samples inputs=p++i::rest by rewrite Split Shape -cats1 -catA.
 have [Written [Kept Ready]]:=hold _ _ _ _ _ _ Tail Before Grant Idle.
 have [_ Pop]:=RFJointLoadLedger.controls choices init start inputs result Init Run _ _ _ _ _ Split Log.
 have Read:release u=true.
 { rewrite Eq in Chosen |- *. exact (RFJointReadValid.released (RFStorage.snapshot v) e op Chosen). }
 split;last exact (conj Written Kept). by rewrite Pop Ready Read.
Qed.
End Execution.
Print Assumptions dequeue.
End RFJointLoadWindow.
