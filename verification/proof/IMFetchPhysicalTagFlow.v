From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchNonemptyRequestTagsStep IMFetchResponseRequestTagOrder.
Module IMFetchPhysicalTagFlow.
Module N:=IMFetchNonemptyRequestTags.IMFetchNonemptyRequestTags.
Module Step:=IMFetchNonemptyRequestTagsStep.IMFetchNonemptyRequestTagsStep.
Module Tag:=IMFetchResponseRequestTagOrder.IMFetchResponseRequestTagOrder.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Inductive flow choices initial whole:P.point choices->T.source->T.source->J.queue->P.point choices->Prop:=
| start:forall reset_inputs inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 flow choices initial whole(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 None None J.cleared(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
| step:forall before after cache relay q first records head enq reset,
 flow choices initial whole before cache relay q first ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 head<4 ->Store.acc 47263%num(A.lane_store(P.actual choices before))=from_nat 2 head ->
 Store.acc 48096%num(A.lane_store(P.actual choices before))=[::enq] ->
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::reset] ->
 N.joint choices initial whole(P.cycle choices after)(P.previous choices after)
 (T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay)
 (T.next_relay(P.cycle choices before)(A.lane_store(P.actual choices before))relay)
 (J.update q reset head enq(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache)) ->
 flow choices initial whole after
 (T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay)
 (T.next_relay(P.cycle choices before)(A.lane_store(P.actual choices before))relay)
 (J.update q reset head enq(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache))first.
Theorem facts choices initial whole current cache relay q first:
 flow choices initial whole current cache relay q first ->
 N.joint choices initial whole(P.cycle choices current)(P.previous choices current)cache relay q /\
 Tag.span choices initial whole first None current cache /\P.cycle choices first=0.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after cache relay q first records head enq reset Past[Old[Trace Zero]]Execution Link Bound Head Enq Reset Next].
 - split.
   + split.
     * split.
       -- split;first exact(FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.initialized choices reset_inputs initial Init).
          split;first exact Logic.I. split;first exact Logic.I. move=>p entry At. discriminate At.
       -- split;first exact Logic.I. move=>p entry At. discriminate At.
     * split.
       -- move=>_. have[root[Root[_ Next]]]:=CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.state_initial_zero choices reset_inputs initial Init.
          exists root. exact(conj Root Next).
       -- move=>p entry At. discriminate At.
   + exact(conj(Tag.same choices initial whole _ None)Logic.eq_refl).
 - split;first exact Next. split;last exact Zero.
   exact(Tag.step choices initial whole first None before cache after records relay Trace Execution Link).
Qed.
Theorem actual_prefix choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 exists cache relay q first,flow choices initial whole current cache relay q first.
Proof.
 move=>Initialize Domain Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - eexists; eexists; eexists; eexists. exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[cache[relay[q[first Flow]]]]:=IH.
   have[Joint _]:=facts _ _ _ _ _ _ _ _ Flow.
   have[head[enq[reset[Bound[Head[Enq[Reset Next]]]]]]]:=Step.actual_step choices reset_sample initial whole before after records cache relay q Initialize Domain Past Link Joint.
   eexists; eexists; eexists;exists first.
   exact(step choices initial whole before after cache relay q first records head enq reset Flow Past Link Bound Head Enq Reset Next).
Qed.
Theorem entry_interval choices initial whole current cache relay q first:
 flow choices initial whole current cache relay q first ->forall position entry,q position=Some entry ->
 exists captured successor oldcache oldrelay records,
 S.execution choices initial whole captured records /\
 J.capture_id entry = P.cycle choices captured /\
 J.capture_store entry=A.lane_store(P.actual choices captured) /\J.request_tag entry=oldcache /\
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole captured successor /\
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices captured)))=false /\
 T.history choices(P.cycle choices captured)(P.previous choices captured)oldcache oldrelay /\
 Tag.span choices initial whole successor
 (T.next_cache(P.cycle choices captured)(A.lane_store(P.actual choices captured))oldcache oldrelay)current cache.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after cache relay q first records head enq reset Past IH Execution Link Bound Head Enq Reset Next];move=>position entry At.
 - discriminate At.
 - unfold J.update in At. destruct reset;first discriminate At.
   case Fresh:(enq&&(position==head))in At.
   + inversion At;subst entry.
     have[Old _]:=facts _ _ _ _ _ _ _ _ Past.
     have CacheHistory:=proj1(proj1(proj1(proj1(proj1 Old)))).
     exists before,after,cache,relay,records.
     split;first exact Execution. split;first reflexivity. split;first reflexivity. split;first reflexivity. split;first exact Link.
     split.
     * move/andP:Fresh=>[Enqueue _]. by rewrite Enq Enqueue.
     * split;first exact CacheHistory. exact(Tag.same choices initial whole after _).
   + have[captured[successor[oldcache[oldrelay[oldrecords[CaptureExec[ID[Store[OldTag[OldLink[OldEnq[History Path]]]]]]]]]]]]:=IH position entry At.
     exists captured,successor,oldcache,oldrelay,oldrecords.
     split;first exact CaptureExec. split;first exact ID. split;first exact Store. split;first exact OldTag.
     split;first exact OldLink. split;first exact OldEnq. split;first exact History.
     exact(Tag.step choices initial whole successor _ before cache after records relay Path Execution Link).
Qed.
Theorem new_request_larger choices reset_sample initial whole current cache relay q first id request:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->flow choices initial whole current cache relay q first ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=false ->cache=Some(id,request) ->
 forall position entry old_id old_request,q position=Some entry ->J.request_tag entry=Some(old_id,old_request) ->Nat.lt old_id id.
Proof.
 move=>Init Domain Flow Enqueue Cache position entry old_id old_request At OldTag.
 have[captured[successor[oldcache[oldrelay[records[Execution[ID[Store[TagAt[Link[OldEnqueue[History Path]]]]]]]]]]]]:=entry_interval _ _ _ _ _ _ _ _ Flow position entry At.
 have Source:oldcache=Some(old_id,old_request)by rewrite -TagAt;exact OldTag.
 have[Age _]:=Tag.tag_age _ _ _ _ _ History. rewrite Source in Age. cbn[Tag.bounded]in Age.
 have New:=Tag.response_new_request choices reset_sample initial whole captured successor current
 (T.next_cache(P.cycle choices captured)(A.lane_store(P.actual choices captured))oldcache oldrelay)
 cache id request Init Domain Link OldEnqueue Path Cache Enqueue.
 lia.
Qed.
Print Assumptions new_request_larger.
Print Assumptions actual_prefix.
End IMFetchPhysicalTagFlow.
