From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchRequestDirect FetchQueuePNPCJointHistory FetchRequestTagReachedPrefix FetchRequestTagHistory FetchRequestQueueJointHistory FrontendIMInstructionDomain LoadSynchronizedReceiptExecution EXMemoryPendingFlowExecution EXMemoryRequestPipelineTrace DUTFrontendPipelineExecution ActualFlatEdgeView ActualRegisterLane.
Module IMFetchAcceptedQueueHistory.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module K:=FetchRequestTagReachedPrefix.FetchRequestTagReachedPrefix.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module Direct:=IMFetchRequestDirect.IMFetchRequestDirect.
Definition accepted store:Prop:=Store.acc 46593%num store=[::true] /\Store.acc 46719%num store=[::true].
Definition tag_accepted(tag:T.source):Prop:=match tag with None=>True|Some(_,request)=>accepted request end.
Definition entries_accepted(q:J.queue):Prop:=forall p entry,q p=Some entry ->tag_accepted(J.request_tag entry).
Definition joint choices initial whole k previous cache relay q:Prop:=
 K.joint choices initial whole k previous cache relay q /\tag_accepted cache /\entries_accepted q.
(* The shadow relay is retained and may capture in bypass mode. Only the
   selector at the actual cache capture is proved direct. *)
Lemma advance_cache k store cache relay:
 tag_accepted cache ->Store.acc 5851%num store=[::true] ->
 (is_zero(Store.acc 5630%num store)=false ->accepted store) ->
 tag_accepted(T.next_cache k store cache relay).
Proof.
 move=>Old Direct Capture. unfold T.next_cache.
 case Hold:(is_zero(Store.acc 5630%num store));first exact Old.
 unfold T.selected. rewrite Direct /=. exact(Capture Hold).
Qed.
Lemma advance_entries k store cache q reset head enq:
 tag_accepted cache ->entries_accepted q ->
 entries_accepted(J.update q reset head enq(J.Entry k store cache)).
Proof.
 move=>Cache Old p entry At. unfold J.update in At. destruct reset;first discriminate At.
 case Fresh:(enq&&(p==head))in At.
 - inversion At;subst entry. exact Cache.
 - exact(Old p entry At).
Qed.
Lemma current_reached choices initial whole current records:
 S.execution choices initial whole current records ->
 E.reached choices initial whole(P.cycle choices current)(A.lane_store(P.actual choices current)).
Proof.
 move=>Execution.
 have Actual:=S.actual_execution choices initial whole current records Execution.
 have Trace:=EF.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Actual.
 exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace(V.view_state(P.actual choices current))(V.view_root(P.actual choices current))).
Qed.
(* One induction constructs the physical ring, request tags, same-prefix
   membership and accepted-handshake provenance together on the actual S run.
   No independently chosen histories are joined by their cycle numbers. *)
Theorem actual_prefix choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 exists cache relay q,joint choices initial whole(P.cycle choices current)(P.previous choices current)cache relay q.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exists None,None,J.cleared. split.
   + split;first exact(FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.initialized choices reset_inputs initial Init).
     split;first exact I. split;first exact I. move=>p entry At. discriminate At.
   + split;first exact I. move=>p entry At. discriminate At.
 - destruct IH as[cache[relay[q[History[Cache Entries]]]]].
   have Reached:=current_reached choices initial whole before records Past.
   have Select:=Direct.actual_direct choices reset_sample initial whole Initialize Domain before records Past.
   have Accepted:=Direct.actual_cache_capture_accepted choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels credit query output v0 v1 Actual Prefix Trace1].
   cbn[P.point_of P.cycle P.previous P.actual]in History,Reached,Select,Accepted|-*.
   have[head[enq[reset Next]]]:=K.actual_step choices initial whole k older i0 s0 cache relay q v0 History Reached.
   exists(T.next_cache k(A.lane_store v0)cache relay),(T.next_relay k(A.lane_store v0)relay),
    (J.update q reset head enq(J.Entry k(A.lane_store v0)cache)).
   split;first exact Next. split.
   + exact(advance_cache k(A.lane_store v0)cache relay Cache Select Accepted).
   + exact(advance_entries k(A.lane_store v0)cache q reset head enq Cache Entries).
Qed.
Theorem entry_request_accepted choices initial whole k previous cache relay q p entry id request:
 joint choices initial whole k previous cache relay q ->q p=Some entry ->J.request_tag entry=Some(id,request) ->
 E.reached choices initial whole id request /\accepted request.
Proof.
 move=>[History[Cache Entries]]At Tag.
 split;first exact(K.entry_original_request choices initial whole k previous cache relay q p entry id request History At Tag).
 have Good:=Entries p entry At. by rewrite Tag in Good.
Qed.
Print Assumptions actual_prefix.
Print Assumptions entry_request_accepted.
End IMFetchAcceptedQueueHistory.
