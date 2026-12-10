From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchRequestChainHistory IBFIdleNoFireActualStep IBFCarryPCInputValid IBFWaitingFirstConsumer IBFWaitingPCRHold IMFetchRequestNoPopAnchor IMFetchNextInputSpan CFNoCaptureControlFacts FetchResetAliases FetchRedirectCancellation IBFHalfwordPCContract IMPCJointInvariantDraft.
Module IMIdleWaitingCursor.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module Flow:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module PCR:=IBFWaitingPCRHold.IBFWaitingPCRHold.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module N:=CFNoCaptureControlFacts.CFNoCaptureControlFacts.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition mode choices(current:P.point choices)q pending(anchor:bits):Prop:=
 (Store.acc 51294%num(A.lane_store(P.actual choices current))=from_nat 2 0 /\
 M.chain_from anchor(L.queued choices current q++L.pending_sources pending)(Q.pc choices current)) \/
 (PCR.waiting(A.lane_store(P.actual choices current)) /\
 C.fit(Fuint 39)(Store.acc 51288%num(A.lane_store(P.actual choices current)))=C.fit(Fuint 39)anchor).
Lemma clear_cancel choices(current:P.point choices):
 is_zero(Store.acc 1343%num(A.lane_store(P.actual choices current)))=true ->
 is_zero(Store.acc 47254%num(A.lane_store(P.actual choices current)))=true ->Cancel.cancel(A.lane_store(P.actual choices current))=false.
Proof.
 move=>Rst Flush.
 have Cache:is_zero(Store.acc 157%num(A.lane_store(P.actual choices current)))=true.
 { rewrite(FetchResetAliases.FetchResetAliases.cache_reset_equal(P.actual choices current))-(FetchResetAliases.FetchResetAliases.shared_reset(P.actual choices current)). exact Rst. }
 have[_[Front _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(P.actual choices current).
 rewrite Front in Flush. unfold Cancel.cancel. rewrite Cache /=.
 case Test:(is_zero(Store.acc 46584%num(A.lane_store(P.actual choices current))));first reflexivity.
 rewrite Test in Flush. discriminate Flush.
Qed.
Lemma history_next choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 exists c1 r1 q1 p1,H.history choices initial whole after c1 r1 q1 seed p1.
Proof.
 move=>Init Domain Run Trace Link. have Physical:=H.physical _ _ _ _ _ _ _ _ _ Trace.
 have[Joint _]:=Flow.facts _ _ _ _ _ _ _ _ Physical.
 have[head[enq[reset[Bound[Head[Enq[Reset Next]]]]]]]:=IMFetchNonemptyRequestTagsStep.IMFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Run Link Joint.
 eexists;eexists;eexists;eexists. exact(H.step choices initial whole before after cache relay q seed pending records head enq reset Trace Run Link Bound Head Enq Reset Next).
Qed.
Theorem actual_no_capture_step choices reset_sample initial whole before after records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->mode choices before q pending anchor ->
 is_zero(Store.acc 1343%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 47254%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 47215%num(A.lane_store(P.actual choices before)))=true ->
 exists c1 r1 q1 p1,H.history choices initial whole after c1 r1 q1 seed p1 /\mode choices after q1 p1 anchor.
Proof.
 move=>Init Domain Run Trace Link Mode Rst Flush NoCapture.
 have[NoFire[Mask IBFReset]]:=N.actual_no_capture choices initial whole before records Run Rst Flush NoCapture.
 have Clear:=clear_cancel choices before Rst Flush.
 destruct Mode as[[State Chain]|[Waiting Value]].
 - have Cases:(Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2 0 /\
 (is_zero(Store.acc 46571%num(A.lane_store(P.actual choices before)))=false \/Store.acc 46570%num(A.lane_store(P.actual choices before))=[::false] \/Store.acc 46318%num(A.lane_store(P.actual choices before))=[::false])) \/
 (exists wait3,Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2(if wait3 then 3 else 2) /\
 is_zero(Store.acc 46571%num(A.lane_store(P.actual choices before)))=true /\IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(A.lane_store(P.actual choices before))=true /\
 Store.acc 51288%num(A.lane_store(P.actual choices after))=Store.acc 46566%num(A.lane_store(P.actual choices before))).
   { destruct Link as[k older i0 s0 i1 s1 tok stores entry labels cache0 query output v0 v1 Actual Prefix Known].
     exact(IBFIdleNoFireActualStep.IBFIdleNoFireActualStep.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State NoFire Mask). }
   destruct Cases as[[NextState [BadReset|[Empty|Ready]]]|[wait3[NextState[Reset[Overwrite Saved]]]]].
   + rewrite IBFReset in BadReset. discriminate BadReset.
   + have NoInput:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=true by rewrite Empty.
     have After:=IMFetchRequestNoPopAnchor.IMFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear(or_introl NoInput).
     destruct After as(c1 & r1 & q1 & p1 & NextTrace & NextChain). exists c1,r1,q1,p1. split;first exact NextTrace. left. exact(conj NextState NextChain).
   + have After:=IMFetchRequestNoPopAnchor.IMFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Clear(or_intror Ready).
     destruct After as(c1 & r1 & q1 & p1 & NextTrace & NextChain). exists c1,r1,q1,p1. split;first exact NextTrace. left. exact(conj NextState NextChain).
   + have Active:=IBFCarryPCInputValid.IBFCarryPCInputValid.overwrite_requires_input(P.actual choices before)Overwrite.
     have PC:=IMFetchNextInputSpan.IMFetchNextInputSpan.actual_input_pc choices reset_sample initial whole before cache relay q seed pending anchor Init Domain Trace Chain Active.
     have After:=history_next choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link.
     destruct After as(c1 & r1 & q1 & p1 & NextTrace). exists c1,r1,q1,p1. split;first exact NextTrace. right. split.
     * destruct wait3;[right|left];exact NextState.
     * by rewrite Saved PC.
 - have NextWaiting:=W.no_capture_waiting choices initial whole before after records Run Link Rst Flush NoCapture Waiting.
   have Held:=PCR.actual_link choices initial whole before after records Run Link Waiting.
   have After:=history_next choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link.
   destruct After as(c1 & r1 & q1 & p1 & NextTrace). exists c1,r1,q1,p1. split;first exact NextTrace. right. split;first exact NextWaiting.
   by rewrite Held.
Qed.
Theorem preserve choices reset_sample initial whole first current anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->W.quiet choices initial whole first current ->
 forall cache relay q seed pending,H.history choices initial whole first cache relay q seed pending ->mode choices first q pending anchor ->
 exists c1 r1 q1 p1,H.history choices initial whole current c1 r1 q1 seed p1 /\mode choices current q1 p1 anchor.
Proof.
 move=>Init Domain Path. induction Path as[current|first before after records Path IH Run Link Eval Rst Flush NoCapture];move=>cache relay q seed pending Trace Seed.
 - exists cache,relay,q,pending. exact(conj Trace Seed).
 - have Before:=IH cache relay q seed pending Trace Seed. destruct Before as(c1 & r1 & q1 & p1 & BeforeTrace & BeforeMode).
   exact(actual_no_capture_step choices reset_sample initial whole before after records c1 r1 q1 seed p1 anchor Init Domain Run BeforeTrace Link BeforeMode Rst Flush NoCapture).
Qed.
Theorem captured_pc choices reset_sample initial whole current records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->H.history choices initial whole current cache relay q seed pending ->
 mode choices current q pending anchor ->F.capturing(A.lane_store(P.actual choices current)) ->
 Store.acc 51299%num(A.lane_store(P.actual choices current))=C.fit(Fuint 39)anchor.
Proof.
 move=>Init Domain Run Trace Mode Capture.
 have[_[_[_[Input[Mask _]]]]]:=F.actual_capture choices initial whole current records Run Domain Capture.
 destruct Mode as[[State Chain]|[Waiting Value]].
 - have Active:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false by rewrite Input.
   have PC:=IMFetchNextInputSpan.IMFetchNextInputSpan.actual_input_pc choices reset_sample initial whole current cache relay q seed pending anchor Init Domain Trace Chain Active.
   by rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc(P.actual choices current)State Mask)PC Fit.fit_uint_low.
 - have PC:=PCR.emission choices initial whole current current(PCR.here choices initial whole current)Waiting Mask.
   by rewrite PC Value.
Qed.
Theorem realized choices reset_sample initial whole current cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->H.history choices initial whole current cache relay q seed pending ->
 mode choices current q pending anchor ->exists claim,J.cursor_realized choices current q pending claim /\J.next_cf_pc claim=low 39 anchor.
Proof.
 move=>Init Domain Trace Mode.
 destruct Mode as[[State Chain]|[Waiting Value]].
 - exists(J.AwaitInput anchor). split;last reflexivity. exact(conj State Chain).
 - have[start Chain]:=IMFetchRequestChainHistory.IMFetchRequestChainHistory.invariant choices reset_sample initial whole current cache relay q seed pending Init Domain Trace.
   destruct Waiting as[State|State].
   + exists(J.WaitingCursor anchor start false). split;last reflexivity.
     split;first exact State. split;last exact Chain. by rewrite !Fit.fit_uint_low in Value.
   + exists(J.WaitingCursor anchor start true). split;last reflexivity.
     split;first exact State. split;last exact Chain. by rewrite !Fit.fit_uint_low in Value.
Qed.
Lemma segment_start_execution choices initial whole first current:
 W.segment choices initial whole first current ->exists records,S.execution choices initial whole first records.
Proof.
 move=>Path. induction Path as[current records Run|start before after records Path IH Run Link Eval].
 - exists records. exact Run.
 - exact IH.
Qed.
Lemma segment_end_execution choices initial whole first current:
 W.segment choices initial whole first current ->exists records,S.execution choices initial whole current records.
Proof.
 move=>Path. induction Path as[current records Run|start before after records Path IH Run Link Eval].
 - by exists records.
 - eexists. exact(S.next choices initial whole before after records Run Link Eval).
Qed.
Theorem first_consumer choices reset_sample initial whole first current cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->W.segment choices initial whole first current ->
 H.history choices initial whole first cache relay q seed pending ->mode choices first q pending anchor ->
 exists pivot, W.quiet choices initial whole first pivot /\W.segment choices initial whole pivot current /\
 (N.canceled(A.lane_store(P.actual choices pivot)) \/
 (F.capturing(A.lane_store(P.actual choices pivot)) /\
 Store.acc 51299%num(A.lane_store(P.actual choices pivot))=C.fit(Fuint 39)anchor) \/
 (pivot=current /\~F.capturing(A.lane_store(P.actual choices current)) /\~N.canceled(A.lane_store(P.actual choices current)))).
Proof.
 move=>Init Domain Path Trace Mode.
 have Found:=W.search choices initial whole first current Path.
 have AtCapture:forall pivot,W.quiet choices initial whole first pivot ->
 W.segment choices initial whole pivot current ->F.capturing(A.lane_store(P.actual choices pivot)) ->
 Store.acc 51299%num(A.lane_store(P.actual choices pivot))=C.fit(Fuint 39)anchor.
 { move=>pivot Quiet Suffix Capture.
   have[c1[r1[q1[p1[NextTrace NextMode]]]]]:=preserve choices reset_sample initial whole first pivot anchor Init Domain Quiet cache relay q seed pending Trace Mode.
   have[records Run]:=segment_start_execution choices initial whole pivot current Suffix.
   exact(captured_pc choices reset_sample initial whole pivot records c1 r1 q1 seed p1 anchor Init Domain Run NextTrace NextMode Capture). }
 destruct Found as[Quiet|[pivot[Quiet[Suffix[Capture|Cancel]]]]].
 - have[records Run]:=segment_end_execution choices initial whole first current Path.
   have Suffix:=W.segment_here choices initial whole current records Run.
   exists current. split;first exact Quiet. split;first exact Suffix.
   destruct(N.classify(A.lane_store(P.actual choices current)))as[Cancel|[Capture|[Reset[Flush NoCapture]]]].
   + by left.
   + right;left. split;first exact Capture. exact(AtCapture current Quiet Suffix Capture).
   + right;right. split;first reflexivity. split.
     * move=>[_[_ Cap]]. rewrite NoCapture in Cap. discriminate Cap.
     * move=>[Bad|Bad];[rewrite Reset in Bad|rewrite Flush in Bad];discriminate Bad.
 - exists pivot. split;first exact Quiet. split;first exact Suffix.
   right;left. split;first exact Capture. exact(AtCapture pivot Quiet Suffix Capture).
 - exists pivot. split;first exact Quiet. split;first exact Suffix. by left.
Qed.
Print Assumptions first_consumer.
Print Assumptions captured_pc.
End IMIdleWaitingCursor.
