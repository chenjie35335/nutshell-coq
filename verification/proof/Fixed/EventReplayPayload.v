From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact CheckerSnapshot CheckerWiring CheckerRoutes RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow RFPortJointBits EventPortSources EventPortVector EventPortSignals MemoryEventActual CSRPortTrapPulse CSRPortPendingInputs CSRPortIFUIntrTypes CSRPortAsyncBits CSRPortEventPacked CSRPortEventPacket CSRPortEventTrace CSRPortEventBanks CSRPortEventIRQSlices CSRPortEventQueuePaths CSRPortEventQueueRead CSRPortDecoderFault CSRPortData ForwardNodes ActualEdgeSnapshot MemoryDataRequest CSRPortResetWarm RFPortJointActive EventPortCommit.
From NutFixed Require Import RFPortJointEventVisible EventPortGuard MemoryAssertion.
From NutFixed Require Import MemoryPayloadRetire CSRPortThreeView EventPortRegisters EventPortDelay
 ReferenceEventValid ReferenceEventPayload PCPortRegisters PCPortReference CommitPCContract
 EventReplayPacket EventReplayWindow EventReplayIdle.
Module EventReplayPayload.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortRegisters.EventPortRegisters EventReplayWindow.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base R.eval_module.
Local Notation event:=EventValidOrigins.committed.
Section Current.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma report:Store.acc 13846%num s=[::event s].
Proof. rewrite -(EventValidOrigins.commit_source snap). exact (EventPortSignals.EventPortSignals.valid snap). Qed.
Lemma off:event s=false -> is_zero (Store.acc 13534%num s)=true.
Proof.
 move=> E. have H:=ReferenceEventValid.ReferenceEventValid.valid_from_commit snap.
 rewrite report E in H. case:(is_zero (Store.acc 13534%num s)) H;[reflexivity|discriminate].
Qed.
Lemma live:event s=true -> is_zero (Store.acc 13846%num s)=false /\ is_zero (Store.acc 11610%num s)=false.
Proof.
 move=> E. split;first by rewrite report E.
 rewrite -(EventValidOrigins.commit_source snap) /EventValidRoute.report /CSRPortData.CSRPortData.active in E.
 have /andP[A _]:=E. exact (negbTE A).
Qed.
End Current.
Section Views.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Lemma delayed:Store.acc 76612%num (lane_store u)=fit (Store.acc 8408%num (lane_store v)).
Proof.
 have Y:=transfer w I1 u Logic.eq_refl. have Z:=transfer v I0 w Logic.eq_refl.
 cbn [reg data width] in Y,Z. by rewrite /fit Y Z /lane_store
  (path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ EventPortSignals.EventPortSignals.dut) !fit_idempotent.
Qed.
End Views.
Definition word y issued:=if event y then zext 32
 (if is_zero (Store.acc 75730%num y) then from_nat 32 19 else CSRPortThreeView.CSRPortThreeView.payload issued)
 else zeros 64.
Definition instruction :difference:=fun y _ x past=>
 let issued:=fit (EventReplayPacket.inst x past) in issued!=fit (word y issued).
Definition address :difference:=fun y w x past=>
 fit (CommitPCContract.CommitPCContract.pc_sign_extension39 (EventReplayPacket.issue_pc x past))!=
 fit (if event y then EventReplayPacket.reference y (w::x::past) else zeros 64).
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Theorem iff6:lo_assert_backend_wbu_checker_checker_assert_81_6 choices tick final <->
 ~failure choices inputs result Instruction instruction.
Proof.
 apply (exact_failure choices inputs result Run Instruction instruction).
 move=> initial pre prev i s0 j s1 k past v w u Init Old Eval.
 have [I _]:=EventReplayPacket.actual _ _ _ _ _ _ _ _ v Old.
 have Snap:=PCPortRegisters.PCPortRegisters.snap u.
 change (fit (Store.acc 76612%num (lane_store u))=fit (Store.acc 13842%num (lane_store u)) <-> instruction (lane_store u) (lane_store w) (lane_store v) past=false).
 rewrite (delayed v w u) /instruction /word /fit fit_idempotent I -agree.
 case E:(event (lane_store u)).
 - have [Live Fire]:=live Snap E.
   have Data:=MemoryPayloadRetire.actual v w u Fire. rewrite /MemoryPayloadRetire.instruction I in Data.
   have Report:=ReferenceEventPayload.ReferenceEventPayload.instruction_when_valid Snap Live.
   change (Store.acc 13842%num (lane_store u)=C.fit (Fuint 64) (zext 32 (Store.acc 19145%num (lane_store u)))) in Report.
   rewrite Report Data fit_idempotent. exact (iff_refl _).
 have Idle:=EventReplayIdle.Instruction.idle Snap (off Snap E).
 change (Store.acc 13842%num (lane_store u)=zeros 64) in Idle.
 rewrite Idle. exact (iff_refl _).
Qed.
Theorem iff7:lo_assert_backend_wbu_checker_checker_assert_80_7 choices tick final <->
 ~failure choices inputs result Address address.
Proof.
 apply (exact_failure choices inputs result Run Address address).
 move=> initial pre prev i s0 j s1 k past v w u Init Old Eval.
 have [_ [P A]]:=EventReplayPacket.actual _ _ _ _ _ _ _ _ v Old.
 have Arch:=EventReplayPacket.advance w u _ (EventReplayPacket.advance v w _ A).
 have Snap:=PCPortRegisters.PCPortRegisters.snap u.
 change (fit (Store.acc 76614%num (lane_store u))=fit (Store.acc 13843%num (lane_store u)) <-> address (lane_store u) (lane_store w) (lane_store v) past=false).
 rewrite (EventPortDelay.EventPortDelay.pc v w u) P /address -agree.
 case E:(event (lane_store u)).
 - have [Live _]:=live Snap E.
   have Report:=ReferenceEventPayload.ReferenceEventPayload.pc_when_valid Snap Live.
   have Link:=path_value Snap _ _ _ _ PCPortReference.PCPortReference.arch_chain.
   change (Store.acc 13843%num (lane_store u)=C.fit (Fuint 64) (Store.acc 11602%num (lane_store u))) in Report.
   change (Store.acc 11602%num (lane_store u)=C.fit (Fuint 64) (Store.acc 11601%num (lane_store u))) in Link.
   rewrite /fit Report Link Arch !fit_idempotent. exact (iff_refl _).
 have Idle:=EventReplayIdle.PC.idle Snap (off Snap E).
 change (Store.acc 13843%num (lane_store u)=zeros 64) in Idle.
 rewrite Idle. exact (iff_refl _).
Qed.
End Run.
Print Assumptions iff6.
Print Assumptions iff7.
End EventReplayPayload.
