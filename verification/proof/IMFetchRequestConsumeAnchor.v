From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchRequestHeadChain IMFetchReadyRequestConsume IMFetchPhysicalFlowUnique FetchResetAliases FetchRedirectCancellation.
Module IMFetchRequestConsumeAnchor.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module Head:=IMFetchRequestHeadChain.IMFetchRequestHeadChain.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module U:=IMFetchPhysicalFlowUnique.IMFetchPhysicalFlowUnique.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module PC:=IMFetchRequestPCActualStep.IMFetchRequestPCActualStep.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module O:=IMFetchPhysicalRequestOrder.IMFetchPhysicalRequestOrder.
Lemma queued_ext choices(current:P.point choices)(q q1:J.queue):
 (forall position,q position=q1 position) ->L.queued choices current q=L.queued choices current q1.
Proof.
 move=>Same.
 have Map:forall positions,map L.entry_source(map q positions)=map L.entry_source(map q1 positions).
 { induction positions as[|position positions IH];first reflexivity.
   cbn. by rewrite Same IH. }
 unfold L.queued,O.queued,FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered. exact(Map _).
Qed.
Lemma uncanceled {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46399%num(A.lane_store view)=[::false] ->Store.acc 46316%num(A.lane_store view)=[::false] ->C.cancel(A.lane_store view)=false.
Proof.
 move=>Reset Flush.
 have CacheQueue:=proj1(FetchResetAliases.FetchResetAliases.actual_equal view).
 have CacheClear:is_zero(Store.acc 157%num(A.lane_store view))=true by rewrite CacheQueue Reset.
 have FlushWord:=proj1(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view).
 rewrite Flush in FlushWord.
 have Redirect:is_zero(Store.acc 46584%num(A.lane_store view))=true.
 { case Zero:(is_zero(Store.acc 46584%num(A.lane_store view)));first reflexivity. rewrite Zero in FlushWord. discriminate FlushWord. }
 by rewrite/C.cancel CacheClear Redirect.
Qed.
Theorem actual_consumption choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=false ->
 Store.acc 46318%num(A.lane_store(P.actual choices before))=[::true] ->
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::false] ->
 Store.acc 46316%num(A.lane_store(P.actual choices before))=[::false] ->
 exists entry rest id request aftercache afterrelay afterq afterpending,
 O.queued choices before q=Some entry::rest /\J.request_tag entry=Some(id,request) /\
 H.history choices initial whole after aftercache afterrelay afterq seed afterpending /\
 M.chain_from(M.request_npc request)(L.queued choices after afterq++L.pending_sources afterpending)(Q.pc choices after).
Proof.
 move=>Init Domain Run Trace Link Active Ready ResetClear FlushClear.
 have Flow:=H.physical _ _ _ _ _ _ _ _ _ Trace.
 have[entry[rest[id[request[Queue[Tag[Accepted TailChain]]]]]]]:=Head.actual_head_tail choices reset_sample initial whole before cache relay q seed pending Init Domain Trace Active.
 have[entry1[rest1[qnext[Queue1[NextFlow NextOrder]]]]]:=IMFetchReadyRequestConsume.IMFetchReadyRequestConsume.actual_consumption choices reset_sample initial whole before after cache relay q seed records Init Domain Flow Run Link Active Ready ResetClear FlushClear.
 rewrite Queue in Queue1. inversion Queue1;subst entry1 rest1.
 have[Joint _]:=F.facts _ _ _ _ _ _ _ _ Flow.
 have[head[enq[reset[Bound[HeadWord[EnqWord[ResetWord Next]]]]]]]:=IMFetchNonemptyRequestTagsStep.IMFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Run Link Joint.
 have AfterTrace:=H.step choices initial whole before after cache relay q seed pending records head enq reset Trace Run Link Bound HeadWord EnqWord ResetWord Next.
 have AfterFlow:=H.physical _ _ _ _ _ _ _ _ _ AfterTrace.
 have[_[_ Same]]:=U.same_cycle choices initial whole _ _ _ _ _ AfterFlow after _ _ _ _ NextFlow Logic.eq_refl.
 have AfterSlots:=queued_ext choices after _ _ Same.
 rewrite/L.queued NextOrder map_cat in AfterSlots.
 have Cancel:=uncanceled(P.actual choices before)ResetClear FlushClear.
 exists entry,rest,id,request. eexists;eexists;eexists;eexists.
 split;first exact Queue. split;first exact Tag. split;first exact AfterTrace.
 rewrite/L.queued AfterSlots/C.advance Cancel.
 case Enq:(is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))).
 - case Accept:(C.accept(A.lane_store(P.actual choices before))).
   + have ActualAccepted:=proj1(C.accept_true _)Accept.
     have Empty:=H.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace ActualAccepted.
     rewrite Empty/L.pending_sources cats0 in TailChain.
     have PCSource:M.request_pc(A.lane_store(P.actual choices before))=Q.pc choices before by exact(FetchIFUUser.FetchIFUUser.actual_user_pc(P.actual choices before)).
     have Advance:=M.chain_append _ _ _ (P.cycle choices before)(A.lane_store(P.actual choices before))TailChain PCSource.
     rewrite(PC.accepted_pc_next choices initial whole before after Link Cancel ActualAccepted) ?cats0.
     exact Advance.
   + have Hold:=PC.idle_request_pc_hold choices initial whole before after Link Cancel Accept.
     rewrite ?cats0 Hold. exact TailChain.
 - have[[pending_id pending_request][Pending Cache]]:=H.response_has_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace Enq.
   have NoAccept:C.accept(A.lane_store(P.actual choices before))=false.
   { case Ac:(C.accept(A.lane_store(P.actual choices before)));last reflexivity.
     have Empty:=H.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace(proj1(C.accept_true _)Ac).
     by rewrite Pending in Empty. }
   rewrite Pending/L.pending_sources in TailChain.
   rewrite Cache/L.pending_sources ?cats0.
   rewrite(PC.idle_request_pc_hold choices initial whole before after Link Cancel NoAccept).
   exact TailChain.
Qed.
Print Assumptions actual_consumption.
End IMFetchRequestConsumeAnchor.
