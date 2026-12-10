From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMAcceptedRequestEpochActivity CacheFakeAcceptedLeavesIdle.
Module IMAcceptedRequestsHaveActivity.
Module E:=IMAcceptedRequestEpochActivity.IMAcceptedRequestEpochActivity.
Module K:=CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module H:=IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.
Lemma segment_execution choices initial whole first current:
 W.segment choices initial whole first current ->exists records,S.execution choices initial whole current records.
Proof.
 move=>Segment. destruct Segment as[current records Run|first before after records Segment Run Link Eval].
 - by exists records.
 - eexists. exact(S.next choices initial whole before after records Run Link Eval).
Qed.
(* Between two genuine accepted IM requests a live cache epoch cannot silently
   disappear: actual reset/redirect or an actual response enqueue is recovered.
   The response need not be assumed to occur eventually. *)
Theorem actual_between_acceptances choices reset_sample initial whole request first current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole request records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole request first ->
 H.accepted(A.lane_store(P.actual choices request)) ->
 W.segment choices initial whole first current ->H.accepted(A.lane_store(P.actual choices current)) ->
 E.activity(A.lane_store(P.actual choices request)) \/E.prior_activity choices initial whole first current.
Proof.
 move=>Init Domain Run Link Accepted Segment CurrentAccepted.
 case Reset:(is_zero(Store.acc 157%num(A.lane_store(P.actual choices request))));last by left;left.
 case Redirect:(is_zero(Store.acc 46584%num(A.lane_store(P.actual choices request))));last by left;right;left.
 have Flush:is_zero(extract 0 0(Store.acc 140%num(A.lane_store(P.actual choices request))))=true.
 { by rewrite(CacheFakeFlushRedirect.CacheFakeFlushRedirect.cache_flush_test(P.actual choices request)). }
 have Capture:=proj2(IMFetchAcceptedCacheCapture.IMFetchAcceptedCacheCapture.actual_capture_iff choices reset_sample initial whole request records Init Domain Run)Accepted.
 have Exit:=CacheFakeAcceptedLeavesIdle.CacheFakeAcceptedLeavesIdle.actual_capture_leaves_idle choices initial whole request records Run Capture Flush Reset.
 have NonIdle:~K.idle choices first.
 { move=>Idle. have Carry:=K.state_carry choices initial whole request first Link.
   destruct Exit as[One|Three].
   - rewrite One in Carry. unfold K.idle in Idle. rewrite Carry in Idle. discriminate Idle.
   - rewrite Three in Carry. unfold K.idle in Idle. rewrite Carry in Idle. discriminate Idle. }
 have[current_records CurrentRun]:=segment_execution choices initial whole first current Segment.
 have CurrentIdle:=IMFetchAcceptedIdleSeed.IMFetchAcceptedIdleSeed.actual_accepted_idle choices reset_sample initial whole current current_records Init Domain CurrentRun CurrentAccepted.
 right. exact(E.nonidle_return_activity choices reset_sample initial whole request first current records Init Domain Run Link Accepted Segment NonIdle CurrentIdle).
Qed.
Print Assumptions actual_between_acceptances.
End IMAcceptedRequestsHaveActivity.
