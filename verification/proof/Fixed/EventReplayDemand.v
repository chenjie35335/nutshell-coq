From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortEventPacket CSRPortEventPacked CSRPortEventTrace
 CSRPortIllegal CSRPortLocal CSRPortALU CSRPortIdleControl CSRPortIdleWiring CSRPortSystemActive
 EventPortVector EventPortSources CSRPortTrapPulse CSRPortModeTime RFPortRun.
From NutFixed Require Import CSRPortAsyncBits CSRPortEventRequests MemoryExceptionRunScope RFPortJointWindow.
From NutFixed Require Import RFPortJointEventVisible EventPortCommit MemoryEventActual.
From NutFixed Require Import MemoryPayloadCausesISA EventReplayCauseInput.
From NutFixed Require Import EventReplayIssue.
Module EventReplayDemand.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventPacket.CSRPortEventPacket CSRPortEventPacked.CSRPortEventPacked
 CSRPortEventTrace.CSRPortEventTrace EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Local Notation aligned_window:=CSRPortTrapPulse.CSRPortTrapPulse.alignment.
Local Notation blocked:=MemoryPayloadCausesISA.blocked.
Definition selected l r:=raised l=raised r /\ cause l=cause r.
Definition compact x y past:=
 (active y 11610%num=true -> selected (signals x (origin past)) (physical y)) /\
 (active x 75994%num=true -> blocked (origin past) /\
   (active y 11610%num=false -> raised (signals x (origin past))=false)).
Definition conditions choices start path (_ _:C.circuit_state) final x y :=
 forall w past, RFObservation.logged choices start path final (y::w::x::past) -> compact x y past.
Lemma unique (a b:mask):vector a=vector b -> a=b.
Proof. destruct a,b. unfold vector. intro E. injection E. intros. subst. reflexivity. Qed.
Lemma actual x y past:
 Store.acc 78466%num x=vector (signals x (origin past)) ->
 (CSRPortTrapPulse.CSRPortTrapPulse.irq x=false <-> blocked (origin past)) ->
 (aligned_window x y <-> compact x y past).
Proof.
 move=> Sync Async. split.
 - move=> [Ready Quiet]. split.
   + move=> Live. have [a [V Same]]:=Ready Live.
     rewrite Sync in V. rewrite (unique _ _ V). exact Same.
   move=> Live. have [Q Stop]:=Quiet Live. split;first exact (proj1 Async Q).
   rewrite /CSRPortTrapPulse.CSRPortTrapPulse.sync Sync in Stop. exact Stop.
 move=> [Ready Quiet]. split.
 - move=> Live. exists (signals x (origin past)). exact (conj Sync (Ready Live)).
 move=> Live. have [Q Stop]:=Quiet Live. split;first exact (proj2 Async Q).
 rewrite /CSRPortTrapPulse.CSRPortTrapPulse.sync Sync. exact Stop.
Qed.
Theorem checked choices init start xs states past
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (Log:RFObservation.logged choices start xs states past)
 phase sample final (v:edge_view choices phase states sample final) y:
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] states sample false=Some final ->
 (aligned_window (lane_store v) y <-> compact (lane_store v) y past).
Proof.
 move=> EX. have Sync:=@synchronous _ _ _ _ _ _ Init Log _ _ _ v.
 rewrite (CSRPortEventRequests.CSRPortEventRequests.expanded v EX) in Sync.
 apply (actual _ _ _ Sync).
 exact (iff_trans (@EventValidIRQVisible.irq_iff _ _ _ _ _ _ Init Log _ _ _ v)
   (MemoryPayloadCausesISA.emitted _ _ _ _ _ Log)).
Qed.
Theorem aligned choices inputs:
 windows choices inputs (conditions choices) ->
 windows choices inputs CSRPortEventRequests.CSRPortEventRequests.aligned.
Proof.
 move=> Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Run EX Mid WB.
 have Need:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Run EX Mid WB.
 unfold ProtocolRun.initial_run in Init.
 have [st [_ [_ History]]]:=RFTrace.replay _ _ _ _ _ Init Run.
 have [past [Log _]]:=RFObservation.from_history _ _ _ _ _ History.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ i1 s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ i2 s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 exact (proj2 (checked _ _ _ _ _ _ Init Log _ _ _ v (lane_store u) EX) (Need (lane_store w) past D)).
Qed.
Theorem silence choices start xs states past:
 RFObservation.logged choices start xs states past ->
 (silent (origin past) <-> blocked (origin past)).
Proof.
 move=> Log.
 exact (iff_trans (EventValidIRQSource.packet _ _ _ _ _ Log) (MemoryPayloadCausesISA.emitted _ _ _ _ _ Log)).
Qed.
Print Assumptions aligned.
Print Assumptions silence.
End EventReplayDemand.
