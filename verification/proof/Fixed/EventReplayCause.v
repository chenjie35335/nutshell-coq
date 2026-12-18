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
From NutFixed Require Import EventReplayWindow EventReplayPayload EventReplayIdle EventReplayDestination
 EventReplayCauseInput ReferenceEventPayload EventPortReferenceVector.
Module EventReplayCause.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector EventPortSources.EventPortSources
 CSRPortEventTrace.CSRPortEventTrace EventReplayWindow.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation event:=EventValidOrigins.committed.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Definition exception y:=if event y then cause (physical y) else 0.
Definition mismatch8:difference:=fun y _ x past=>
 from_nat 64 (EventReplayCauseInput.code x (signals x (origin past)))!=from_nat 64 (exception y).
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Lemma reference {p st te} (snap:S.snapshot choices p final st te):
 Store.acc 13844%num (C.current_values st)=fit (from_nat 64 (exception (C.current_values st))).
Proof.
 rewrite /exception. case E:(event (C.current_values st)).
 - have [Live Fire]:=EventReplayPayload.live snap E.
   have Dest:=EventReplayDestination.routed _ _ _ Run _ (S.root snap) E.
   have Flags:=actual_flags snap.
   rewrite -(EventValidOrigins.commit_source snap) /EventValidRoute.report /CSRPortData.CSRPortData.active in E.
   have /andP[_ Raised]:=E.
   rewrite (ReferenceEventPayload.ReferenceEventPayload.cause_when_valid snap Live) /fit.
   rewrite /destination in Dest.
   case D:(is_zero (Store.acc 19152%num (C.current_values st))) in Dest *;move:Dest=>[Mode [Lo Hi]].
   + rewrite (EventPortReferenceVector.EventPortReferenceVector.machine snap _ Flags Fire (negbTE Raised) Mode Lo Hi). reflexivity.
   rewrite (EventPortReferenceVector.EventPortReferenceVector.supervisor snap _ Flags Fire (negbTE Raised) Mode Lo Hi). reflexivity.
 rewrite (EventReplayIdle.Cause.idle snap (EventReplayPayload.off snap E)). reflexivity.
Qed.
Theorem iff8:lo_assert_backend_wbu_checker_checker_assert_79_8 choices tick final <->
 ~failure choices inputs result Cause mismatch8.
Proof.
 apply (exact_failure choices inputs result Run Cause mismatch8).
 move=> initial pre prev i s0 j s1 k past v w u Init Old Eval.
 have Sync:=@CSRPortEventPacked.CSRPortEventPacked.synchronous _ _ _ _ _ _ Init Old _ _ _ v.
 rewrite (CSRPortEventRequests.CSRPortEventRequests.expanded v Eval) in Sync.
 have Dut:=EventReplayCauseInput.delay v w u _ Sync.
 have Ref:=reference (PCPortRegisters.PCPortRegisters.snap u).
 change (fit (Store.acc 76933%num (lane_store u))=fit (Store.acc 13844%num (lane_store u)) <-> mismatch8 (lane_store u) (lane_store w) (lane_store v) past=false).
 rewrite Dut /mismatch8 -agree /lane_store Ref /fit fit_idempotent !fit_uint_low.
 have Exact:forall n,low 64 (from_nat 64 n)=from_nat 64 n.
 { move=> n. have H:=low_size (from_nat 64 n). by rewrite size_from_nat in H. }
 rewrite !Exact. exact (iff_refl _).
Qed.
End Run.
Print Assumptions iff8.
End EventReplayCause.
