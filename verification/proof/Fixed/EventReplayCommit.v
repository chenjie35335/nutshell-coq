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
From NutFixed Require Import EventReplayPacket EventReplayProgram CSRPortThreeView CSRPortPCPulse MemoryPayloadRetire.
Module EventReplayCommit.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation event:=EventValidOrigins.committed.
Local Notation fires:=CSRPortPCPulse.CSRPortPCPulse.fires.
Definition instruction y x past:=if is_zero (Store.acc 75730%num y) then from_nat 32 19
 else CSRPortThreeView.CSRPortThreeView.payload (C.fit (Fuint 64) (EventReplayPacket.inst x past)).
Definition faults y x past:=EventReplayProgram.exceptions y (instruction y x past).
Definition report y w x past:=fires w && raised (faults y x past).
Definition number y w x past:=if report y w x past then cause (faults y x past) else 0.
Section Views.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store w).
Local Notation y:=(lane_store u).
Variables (initial:C.circuit_state) (pre:seq C.sample) (past:seq Store.t).
Hypothesis Old:RFObservation.logged choices initial pre older past.
Lemma expanded:is_zero (Store.acc 11610%num y)=false -> physical y=faults y x past.
Proof.
 move=> Fire.
 have [I _]:=EventReplayPacket.actual _ _ _ _ _ _ _ _ v Old.
 have R:=MemoryPayloadRetire.actual v w u Fire.
 rewrite /MemoryPayloadRetire.instruction I in R.
 have H:=EventReplayProgram.actual (PCPortRegisters.PCPortRegisters.snap u) Fire.
 change (physical y=EventReplayProgram.exceptions y (Store.acc 19145%num y)) in H.
 rewrite R in H. exact H.
Qed.
Theorem actual:event y=report y z x past /\
 (if event y then cause (physical y) else 0)=number y z x past.
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap u.
 have Pulse:=proj1 (CSRPortPCPulse.CSRPortPCPulse.pulse w u).
 have Active:=EventValidOrigins.commit_source Snap.
 rewrite /EventValidRoute.report /CSRPortData.CSRPortData.active (reference_decision Snap) in Active.
 change ((~~is_zero (Store.acc 11610%num y) && raised (physical y))=event y) in Active.
 rewrite /number /report -Active -Pulse.
 case Fire:(is_zero (Store.acc 11610%num y));first exact (conj Logic.eq_refl Logic.eq_refl).
 rewrite (expanded Fire). exact (conj Logic.eq_refl Logic.eq_refl).
Qed.
End Views.
Print Assumptions actual.
End EventReplayCommit.
