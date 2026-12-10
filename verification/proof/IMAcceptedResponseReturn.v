From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchAcceptedIdleSeed CacheCompletionCancelHistory CacheFakeFlushRedirect.
Module IMAcceptedResponseReturn.
Module O:=CachePendingFlagOriginSpan.CachePendingFlagOriginSpan.
Module H:=CacheCompletionCancelHistory.CacheCompletionCancelHistory.
Module R:=CacheFakeFlushRedirect.CacheFakeFlushRedirect.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Definition redirect_or_response(store:Store.t):Prop:=is_zero(Store.acc 46584%num store)=false \/Store.acc 48096%num store=[::true].
Lemma actual_event_normalize choices initial whole first current:
 O.witnessed choices initial whole first current H.completion_event ->
 O.witnessed choices initial whole first current redirect_or_response.
Proof.
 move=>[edge[successor[records[Prefix[Run[Link[Suffix Event]]]]]]].
 exists edge,successor,records. split;first exact Prefix. split;first exact Run.
 split;first exact Link. split;first exact Suffix.
 destruct Event as[CacheFlush|[IFUFlush|Response]].
 - left. unfold O.flush_event in CacheFlush. by rewrite(R.cache_flush_test(P.actual choices edge))in CacheFlush.
 - left. by rewrite(R.response_flush_test(P.actual choices edge))in IFUFlush.
 - by right.
Qed.
Theorem actual_return choices reset_sample initial whole request first current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole request records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole request first ->
 IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted(A.lane_store(P.actual choices request)) ->
 W.segment choices initial whole first current ->
 Store.acc 5591%num(A.lane_store(P.actual choices current))=from_nat 3 5 ->
 Store.acc 5591%num(C.next_registers(V.view_state(P.actual choices current)))=zeros 3 ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=true ->
 is_zero(Store.acc 157%num(A.lane_store(P.actual choices current)))=false \/
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices current)))=false \/
 O.witnessed choices initial whole first current redirect_or_response.
Proof.
 move=>Init Domain Run Link Accepted Segment State Next NoEnqueue.
 have Idle:=IMFetchAcceptedIdleSeed.IMFetchAcceptedIdleSeed.actual_accepted_idle choices reset_sample initial whole request records Init Domain Run Accepted.
 destruct(H.actual_no_enqueue_return choices initial whole request first current records Run Link Idle Segment State Next NoEnqueue)as[Reset|[Flush|Past]].
 - by left.
 - right;left. by rewrite(R.response_flush_test(P.actual choices current))in Flush.
 - right;right. exact(actual_event_normalize choices initial whole first current Past).
Qed.
Print Assumptions actual_return.
End IMAcceptedResponseReturn.
