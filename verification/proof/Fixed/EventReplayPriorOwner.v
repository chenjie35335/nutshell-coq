From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 RFPortObservation RFPortStorage RFPortJointWindow CSRPortPCFIFO CSRPortPCProtocol CSRPortPCXGate
 CSRPortData CSRPortIdleWiring CSRPortEventRequests CSRPortEventTrace CSRPortPCResolved77
 RFPortJointFlushLine RFPortJointBusyOrigin CSRPortIFUWalkBusy RFPortJointTokenPriorFault
 RFPortJointClockPins CSRPortIFUTrapData CSRPortIdleControl RFPortJointNoA RFPortJointAlignFault
 RFPortJointFaultProjection RFPortJointClockEX RFPortJointClockLSU RFPortJointClearHistory
 RFPortJointWalkFinal LSUIdleHistory LSUResponseStateBits LSUResponseOutput LSUResponseStateCone
 LSUResponsePredecessor LSUResponseTransition RFPortJointTokenHistory RFPortJointTokenTranslated
 RFPortJointWalkMark RFPortJointWalkClear RFPortJointExitProtocol RFPortJointWalkRegisters
 EventPortCommit MemoryPayloadPending.
From NutFixed Require Import RFPortRun CSRPortLog CSRPortModeTime RFPortCSRHistory CSRPortHistoryExtras
 EventReplayDemand EventReplayPriorLines EventReplayPriorLSU MemoryLaneReports.
Module EventReplayPriorOwner.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortData.CSRPortData CSRPortEventRequests.CSRPortEventRequests CSRPortEventTrace.CSRPortEventTrace.
Local Notation windows:=CSRPortModeTime.CSRPortModeTime.windows.
Local Notation memory:=EventReplayPriorLines.memory.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation page:=MemoryLaneReports.MemoryLaneReports.page.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp R.eval_module.
Definition faults y:=has (page y) (bank true)||has (page y) (bank false).
Definition recovers choices start path (_ _:C.circuit_state) final x y:=
 forall q past, RFObservation.logged choices start path final (y::q::x::past) ->
 active y 11610%num=true ->
 (memory y && EventReplayPriorLSU.first x)=faults y /\
 (memory y=true /\ MemoryPayloadPending.open_request past <->faults y=true).
Theorem recovered choices inputs:
 lo_assumptions_along choices inputs ->
 windows choices inputs (EventReplayDemand.conditions choices) ->
 windows choices inputs (recovers choices).
Proof.
 move=> Along D start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB q past Log Live.
 have Raw:=D _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB q past Log.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [older [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have C0:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Unique:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log C0.
 have E:past=older:=f_equal (fun h:seq Store.t=>behead (behead (behead h))) Unique.
 subst older.
 have [Phase Separate]:=EventReplayPriorLSU.owner choices inputs start Init Along xs i j k tail prev s0 s1 s2 past
   v w u Cut Old Live.
 have Pending:=proj1 (EventReplayPriorLSU.actual choices inputs start Init Along xs i j k tail prev s0 s1 s2 past
   v w u Cut Old Live EX).
 have [Raised Cause]:=proj1 Raw Live.
 have H:=EventReplayPriorLines.transport (RFStorage.snapshot u) (signals (lane_store v) (origin past))
   Live Raised Cause Separate.
 have Link:(memory (lane_store u) && EventReplayPriorLSU.page (lane_store v))=faults (lane_store u):=H.
 split;first exact (Logic.eq_trans (f_equal (andb (memory (lane_store u))) Phase) Link).
 rewrite -Link Bool.andb_true_iff.
 split.
 - move=> [M G]. exact (conj M (proj1 Pending G)).
 move=> [M G]. exact (conj M (proj2 Pending G)).
Qed.
Print Assumptions recovered.
End EventReplayPriorOwner.
