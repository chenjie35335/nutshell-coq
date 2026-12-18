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
From NutFixed Require Import EventReplayWindow EventReplayPacket EventReplayCommit EventReplayInstruction
 EventReplayPayload EventReplayCause EventReplayIssue EventReplayValid EventReplayCauseInput MemoryPayloadCausesISA CommitPCContract.
From NutFixed Require Import EventReplayDetail MemoryPayloadResolved CSRPortPCPulse MemoryPayloadBlend MemoryPayloadRetire
 MemoryDataAddressReference EventReplayIFetch EventReplayIChoice CSRPortThreeView.
Module EventReplayArchitectural.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane EventReplayWindow
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation physical:=EventPortSources.EventPortSources.physical.
Local Notation cause:=EventPortVector.EventPortVector.cause.
Local Notation raised:=EventPortVector.EventPortVector.raised.
Local Notation fires:=CSRPortPCPulse.CSRPortPCPulse.fires.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Local Notation missing:=(EventReplayIFetch.denied choices tick).
Definition instruction y x past:=if missing y then from_nat 32 19 else
 CSRPortThreeView.CSRPortThreeView.payload (fit (EventReplayPacket.inst x past)).
Definition exceptions y w x past:=EventReplayDetail.exceptions y w
 (instruction y x past) (MemoryPayloadResolved.height y (w::x::past))
 (MemoryPayloadResolved.entry y (w::x::past)) (missing y).
Definition event y w x past:=fires w && raised (exceptions y w x past).
Definition selected_cause y w x past:=if event y w x past then cause (exceptions y w x past) else 0.
Local Notation delivered:=EventReplayIssue.conflict.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Definition diff6:difference:=fun y w x past=>
 let a:=fit (EventReplayPacket.inst x past) in
 if event y w x past then if missing y then a!=from_nat 64 19
 else high 32 a!=zeros 32 else a!=zeros 64.
Definition diff7:difference:=fun y w x past=>
 fit (CommitPCContract.CommitPCContract.pc_sign_extension39 (EventReplayPacket.issue_pc x past))!=
 fit (if event y w x past then EventReplayPacket.reference y (w::x::past) else zeros 64).
Definition diff8:difference:=fun y w x past=>
 from_nat 64 (EventReplayIssue.number x past)!=
 from_nat 64 (selected_cause y w x past).
Definition early f:difference:=match f with
 |Instruction=>EventReplayInstruction.difference6|Address=>EventReplayPayload.address|Cause=>EventReplayCause.mismatch8 end.
Definition field f:difference:=match f with Instruction=>diff6|Address=>diff7|Cause=>diff8 end.
Lemma sources initial stores st:
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final stores ->
 C.state_at [::] final=Some st ->
 EventValidOrigins.committed (C.current_values st)=mismatch event stores /\
 forall f,mismatch (early f) stores=mismatch (field f) stores.
Proof.
 move=> Init Log Root.
 have [state [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst st.
 case Small:(size stores<3).
 { have Quiet:=EventValidRoute.cold choices inputs result initial stores state te Init Log Snap Small.
   rewrite (EventValidOrigins.commit_source Snap) in Quiet.
   destruct stores as [|y [|w [|x past]]];try discriminate Small.
   all: split;[exact Quiet|move=> f;reflexivity]. }
 destruct stores as [|y [|z [|x past]]];try discriminate Small.
 have [p2 [s1 [k [uv [Tail [U [Full WB]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W [S1 Mid]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [Old [X [S0 EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 subst y z x.
 have Last:=view_root uv. rewrite (S.root Snap) in Last. have Eq:=Some_inj Last. subst state.
 have [A0 B0]:=EventReplayCommit.actual v wv uv initial pre past Old.
 have [I _]:=EventReplayPacket.actual _ _ _ _ _ _ _ _ v Old.
 have Pulse:=proj1 (CSRPortPCPulse.CSRPortPCPulse.pulse wv uv).
 pose y:=lane_store uv. pose z:=lane_store wv. pose x:=lane_store v.
 have Fetch:is_zero (Store.acc 75730%num y)=missing y:=
   EventReplayIFetch.actual Snap (EventReplayIChoice.actual _ _ _ Run).
 have Source:fires z=true ->
   physical y=exceptions y z x past.
 { move=> Fire. have Live:is_zero (Store.acc 11610%num y)=false:=negbTE (Logic.eq_trans Pulse Fire).
   have Word:=MemoryPayloadRetire.actual v wv uv Live.
   rewrite /MemoryPayloadRetire.instruction I in Word.
   have Heights:forall r,List.In r (MemoryDataAddressReference.MemoryDataAddressReference.st++
      MemoryDataAddressReference.MemoryDataAddressReference.ld) ->
     Store.acc (MemoryPayloadBlend.off r 55%num) y=MemoryPayloadResolved.height y (z::x::past).
   { move=> r M. exact (proj1 (MemoryPayloadResolved.actual Snap _ initial (samples inputs) (z::x::past) Init Log r M)). }
   have Entries:forall r,List.In r (MemoryDataAddressReference.MemoryDataAddressReference.st++
      MemoryDataAddressReference.MemoryDataAddressReference.ld) ->
     Store.acc (MemoryPayloadBlend.off r 55%num) y<>from_nat 2 3 ->
     Store.acc (MemoryPayloadBlend.off r 157%num) y=MemoryPayloadResolved.entry y (z::x::past).
   { move=> r M. exact (proj2 (MemoryPayloadResolved.actual Snap _ initial (samples inputs) (z::x::past) Init Log r M)). }
   have D:=EventReplayDetail.actual wv uv Live _ _ Heights Entries.
   rewrite Word in D. rewrite /exceptions /instruction -Fetch. exact D. }
 have A:EventValidOrigins.committed y=event y z x past.
 { change (EventValidOrigins.committed y=EventReplayCommit.report y z x past) in A0.
   rewrite A0 /EventReplayCommit.report /event.
   case P:(fires z);last reflexivity.
   have T:=Source P. have L:is_zero (Store.acc 11610%num y)=false:=negbTE (Logic.eq_trans Pulse P).
   have Expanded:=EventReplayCommit.expanded v wv uv initial pre past Old L.
   exact (congr1 raised (Logic.eq_trans (Logic.eq_sym Expanded) T)). }
 have B:(if EventValidOrigins.committed y then cause (physical y) else 0)=selected_cause y z x past.
 { rewrite A /selected_cause /event.
   case P:(fires z);last reflexivity. rewrite (Source P). reflexivity. }
 unfold y,z,x in A,B. unfold y in Fetch.
 split;first exact A.
 move=> [||];cbn [mismatch early field].
 - by rewrite /EventReplayInstruction.difference6 /diff6 A Fetch.
 - by rewrite /EventReplayPayload.address /diff7 A.
 have Q:=EventReplayIssue.encoded (PCPortRegisters.PCPortRegisters.snap v) past.
 change (EventReplayCauseInput.code (lane_store v) (signals (lane_store v) (origin past))=
    EventReplayIssue.number (lane_store v) past) in Q.
 rewrite /EventReplayCause.mismatch8 /diff8 /EventReplayCause.exception B Q. reflexivity.
Qed.
Lemma equivalent f: ~failure choices inputs result f (early f) <-> ~failure choices inputs result f (field f).
Proof.
 split.
 - move=> No [st [stores [Root [[initial [Init Log]] [On Q]]]]]. apply No. exists st,stores.
   rewrite (proj2 (sources _ _ _ Init Log Root) f).
   exact (conj Root (conj (ex_intro _ initial (conj Init Log)) (conj On Q))).
 move=> No [st [stores [Root [[initial [Init Log]] [On Q]]]]]. apply No. exists st,stores.
 rewrite (proj2 (sources _ _ _ Init Log Root) f) in Q.
 exact (conj Root (conj (ex_intro _ initial (conj Init Log)) (conj On Q))).
Qed.
Theorem iff6:lo_assert_backend_wbu_checker_checker_assert_81_6 choices tick final <->
 ~failure choices inputs result Instruction diff6.
Proof. exact (iff_trans (EventReplayInstruction.iff6 _ _ _ Run) (equivalent Instruction)). Qed.
Theorem iff7:lo_assert_backend_wbu_checker_checker_assert_80_7 choices tick final <->
 ~failure choices inputs result Address diff7.
Proof. exact (iff_trans (EventReplayPayload.iff7 _ _ _ Run) (equivalent Address)). Qed.
Theorem iff8:lo_assert_backend_wbu_checker_checker_assert_79_8 choices tick final <->
 ~failure choices inputs result Cause diff8.
Proof. exact (iff_trans (EventReplayCause.iff8 _ _ _ Run) (equivalent Cause)). Qed.
Definition diff10 stores:Prop:=
 (mismatch event stores=true /\ ~delivered stores) \/ (mismatch event stores=false /\ delivered stores).
Definition failed10:=exists st stores,C.state_at [::] final=Some st /\
 RFObservation.actual_log choices inputs result stores /\ enabled event_valid choices tick st /\ diff10 stores.
Theorem iff10:lo_assert_backend_wbu_checker_checker_assert_77_10 choices tick final <-> ~failed10.
Proof.
 rewrite (EventReplayValid.iff10 _ _ _ Run). split.
 - move=> No [st [stores [Root [[initial [Init Log]] [On Q]]]]]. apply No. exists st,stores.
   have H:=EventReplayIssue.same _ _ _ _ _ Log.
   rewrite /EventReplayValid.discrepancy (proj1 (sources _ _ _ Init Log Root)).
   unfold diff10 in Q. destruct Q as [[R N]|[R D]].
   + exact (conj Root (conj (ex_intro _ initial (conj Init Log)) (conj On (or_introl (conj R (fun X=>N (proj1 H X))))))).
   have Q:(mismatch event stores=true /\ ~MemoryPayloadCausesISA.conflict stores) \/ (mismatch event stores=false /\ MemoryPayloadCausesISA.conflict stores):=or_intror (conj R (proj2 H D)).
   exact (conj Root (conj (ex_intro _ initial (conj Init Log)) (conj On Q))).
 move=> No [st [stores [Root [[initial [Init Log]] [On Q]]]]]. apply No. exists st,stores.
 have H:=EventReplayIssue.same _ _ _ _ _ Log.
 rewrite /EventReplayValid.discrepancy (proj1 (sources _ _ _ Init Log Root)) in Q.
 destruct Q as [[R N]|[R D]].
 - exact (conj Root (conj (ex_intro _ initial (conj Init Log)) (conj On (or_introl (conj R (fun X=>N (proj2 H X))))))).
 have Q:diff10 stores:=or_intror (conj R (proj1 H D)).
 exact (conj Root (conj (ex_intro _ initial (conj Init Log)) (conj On Q))).
Qed.
End Run.
Print Assumptions iff6.
Print Assumptions iff7.
Print Assumptions iff8.
Print Assumptions iff10.
End EventReplayArchitectural.
