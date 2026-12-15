From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchRequestHeadChain IMCFetchReadyRequestConsume IMCFetchPhysicalFlowUnique FetchResetAliases FetchRedirectCancellation.
Module IMCFetchRequestConsumeAnchor.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma queued_ext choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(q q1:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue):
 (forall position,q position=q1 position) ->IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices current q=IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices current q1.
Proof.
 move=>Same.
 have Map:forall positions,map IMCFetchRequestSourceList.IMCFetchRequestSourceList.entry_source(map q positions)=map IMCFetchRequestSourceList.IMCFetchRequestSourceList.entry_source(map q1 positions).
 { induction positions as[|position positions IH];first reflexivity.
   cbn. by rewrite Same IH. }
 unfold IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued,IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued,FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered. exact(Map _).
Qed.
Lemma uncanceled {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 46316%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
Proof.
 move=>Reset Flush.
 have CacheQueue:=proj1(FetchResetAliases.FetchResetAliases.actual_equal view).
 have CacheClear:is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite CacheQueue Reset.
 have FlushWord:=proj1(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view).
 rewrite Flush in FlushWord.
 have Redirect:is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Zero:(is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity. rewrite Zero in FlushWord. discriminate FlushWord. }
 by rewrite/IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel CacheClear Redirect.
Qed.
Theorem actual_consumption choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 Store.acc 46316%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 exists entry rest id request aftercache afterrelay afterq afterpending,
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices before q=Some entry::rest /\FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry=Some(id,request) /\
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after aftercache afterrelay afterq seed afterpending /\
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from(FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_npc request)(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices after afterq++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources afterpending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after).
Proof.
 move=>Init Domain Run Trace Link Active Ready ResetClear FlushClear.
 have Flow:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ Trace.
 have[entry[rest[id[request[Queue[Tag[Accepted TailChain]]]]]]]:=IMCFetchRequestHeadChain.IMCFetchRequestHeadChain.actual_head_tail choices reset_sample initial whole before cache relay q seed pending Init Domain Trace Active.
 have[entry1[rest1[qnext[Queue1[NextFlow NextOrder]]]]]:=IMCFetchReadyRequestConsume.IMCFetchReadyRequestConsume.actual_consumption choices reset_sample initial whole before after cache relay q seed records Init Domain Flow Run Link Active Ready ResetClear FlushClear.
 rewrite Queue in Queue1. inversion Queue1;subst entry1 rest1.
 have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Flow.
 have[head[enq[reset[Bound[HeadWord[EnqWord[ResetWord Next]]]]]]]:=IMCFetchNonemptyRequestTagsStep.IMCFetchNonemptyRequestTagsStep.actual_step choices reset_sample initial whole before after records cache relay q Init Domain Run Link Joint.
 have AfterTrace:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.step choices initial whole before after cache relay q seed pending records head enq reset Trace Run Link Bound HeadWord EnqWord ResetWord Next.
 have AfterFlow:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ AfterTrace.
 have[_[_ Same]]:=IMCFetchPhysicalFlowUnique.IMCFetchPhysicalFlowUnique.same_cycle choices initial whole _ _ _ _ _ AfterFlow after _ _ _ _ NextFlow Logic.eq_refl.
 have AfterSlots:=queued_ext choices after _ _ Same.
 rewrite/IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued NextOrder map_cat in AfterSlots.
 have Cancel:=uncanceled(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)ResetClear FlushClear.
 exists entry,rest,id,request. eexists;eexists;eexists;eexists.
 split;first exact Queue. split;first exact Tag. split;first exact AfterTrace.
 rewrite/IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued AfterSlots/IMCFetchActivePendingStep.IMCFetchActivePendingStep.advance Cancel.
 case Enq:(is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
 - case Accept:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
   + have ActualAccepted:=proj1(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept_true _)Accept.
     have Empty:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace ActualAccepted.
     rewrite Empty/IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources cats0 in TailChain.
     have PCSource:FetchRequestSourceChainMath.FetchRequestSourceChainMath.request_pc(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices before by exact(FetchIFUUser.FetchIFUUser.actual_user_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
     have Advance:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_append _ _ _ (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))TailChain PCSource.
     rewrite(IMCFetchRequestPCActualStep.IMCFetchRequestPCActualStep.accepted_pc_next choices initial whole before after Link Cancel ActualAccepted) ?cats0.
     exact Advance.
   + have Hold:=IMCFetchRequestPCActualStep.IMCFetchRequestPCActualStep.idle_request_pc_hold choices initial whole before after Link Cancel Accept.
     rewrite ?cats0 Hold. exact TailChain.
 - have[[pending_id pending_request][Pending Cache]]:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.response_has_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace Enq.
   have NoAccept:IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false.
   { case Ac:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)));last reflexivity.
     have Empty:=IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.acceptance_has_no_pending choices reset_sample initial whole before records cache relay q seed pending Init Domain Run Trace(proj1(IMCFetchActivePendingStep.IMCFetchActivePendingStep.accept_true _)Ac).
     by rewrite Pending in Empty. }
   rewrite Pending/IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources in TailChain.
   rewrite Cache/IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources ?cats0.
   rewrite(IMCFetchRequestPCActualStep.IMCFetchRequestPCActualStep.idle_request_pc_hold choices initial whole before after Link Cancel NoAccept).
   exact TailChain.
Qed.
End IMCFetchRequestConsumeAnchor.
