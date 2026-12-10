From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchActualEpochTag IMFetchLastAcceptedSuccessor IMAcceptedRequestsHaveActivity SynchronizedReachedPrefixSegment FetchCacheResponseEnqueueClear.
Module IMFetchLatestEpochResponse.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module H:=IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.
Module Act:=IMAcceptedRequestEpochActivity.IMAcceptedRequestEpochActivity.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Lemma first_edge choices initial whole first current:
 W.segment choices initial whole first current ->first=current \/
 exists next records,S.execution choices initial whole first records /\
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole first next /\W.segment choices initial whole next current.
Proof.
 move=>Segment. induction Segment as[current records Run|first before after records Segment IH Run Link Eval].
 - by left.
 - right. destruct IH as[Same|[next[oldrecords[Past[Step Suffix]]]]].
   + subst before. exists after,records. split;first exact Run. split;first exact Link.
     exact(W.segment_here choices initial whole after _(S.next choices initial whole first after records Run Link Eval)).
   + exists next,oldrecords. split;first exact Past. split;first exact Step.
     exact(W.followed choices initial whole next before after records Suffix Run Link Eval).
Qed.
Definition recovery(store:Store.t):Prop:=is_zero(Store.acc 157%num store)=false \/is_zero(Store.acc 46584%num store)=false.
Theorem actual_latest_epoch choices reset_sample initial whole current records cache relay q seed old_id request:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->F.flow choices initial whole current cache relay q seed ->
 cache=Some(old_id,request) ->H.accepted(A.lane_store(P.actual choices current)) ->
 recovery request \/
 exists point successor source_records,
 S.execution choices initial whole point source_records /\
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole point successor /\
 Nat.lt old_id(P.cycle choices point) /\Nat.lt(P.cycle choices point)(P.cycle choices current) /\
 (recovery(A.lane_store(P.actual choices point)) \/
 (is_zero(Store.acc 48096%num(A.lane_store(P.actual choices point)))=false /\
 exists source_relay source_q source_seed,
 F.flow choices initial whole point(Some(old_id,request))source_relay source_q source_seed)).
Proof.
 move=>Init Domain Run Flow At CurrentAccepted.
 have Origin:=IMFetchLastAcceptedSuccessor.IMFetchLastAcceptedSuccessor.last_accepted_interval choices reset_sample initial whole current cache relay q seed Init Domain Flow old_id request At.
 destruct Origin as[accepted[next0[oldrecords[OldRun[OldCycle[OldStore[Accepted[OldLink OldSpan]]]]]]]].
 have Reached0:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.link_before_reached choices initial whole accepted next0 OldLink.
 rewrite OldStore in Reached0.
 have Reached:E.reached choices initial whole old_id request:=@Logic.eq_rect nat(P.cycle choices accepted)(fun id=>E.reached choices initial whole id request)Reached0 old_id OldCycle.
 have NextCycle:=PF.link_cycle _ _ _ _ _ _ OldLink.
 have TailCycle:=IMFetchResponseRequestTagOrder.IMFetchResponseRequestTagOrder.cycle_order _ _ _ _ _ _ _ OldSpan.
 have OldAge:Nat.lt old_id(P.cycle choices current)by lia.
 have Window:=SynchronizedReachedPrefixSegment.SynchronizedReachedPrefixSegment.actual_reached_segment choices initial whole current records old_id request Run Reached(Nat.lt_le_incl _ _ OldAge).
 destruct Window as[origin[origin_records[OriginRun[Cycle[Segment Store]]]]].
 have First:=first_edge choices initial whole origin current Segment.
 destruct First as[Same|[first[first_records[FirstRun[FirstLink Suffix]]]]].
 { have Equal:=f_equal(P.cycle choices)Same. rewrite Cycle in Equal. exfalso. lia. }
 have AcceptedActual:H.accepted(A.lane_store(P.actual choices origin))by rewrite Store.
 have[Start|Event]:=IMAcceptedRequestsHaveActivity.IMAcceptedRequestsHaveActivity.actual_between_acceptances choices reset_sample initial whole origin first current first_records Init Domain FirstRun FirstLink AcceptedActual Suffix CurrentAccepted.
 - left. rewrite Store in Start. destruct Start as[Reset|[Redirect|Response]];[by left|by right|].
   have Idle:=IMFetchAcceptedIdleSeed.IMFetchAcceptedIdleSeed.actual_accepted_idle choices reset_sample initial whole origin first_records Init Domain FirstRun AcceptedActual.
   have Clear:=FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue(P.actual choices origin)Idle.
   rewrite Store Response in Clear. discriminate Clear.
 - destruct Event as[point[successor[source_records[Prefix[Past[Link[Earlier Activity]]]]]]].
   have FirstCycle:=PF.link_cycle _ _ _ _ _ _ FirstLink.
   have SourceCycle:=Act.segment_cycle _ _ _ _ _ Prefix.
   have SourceAge:Nat.lt old_id(P.cycle choices point)by lia.
   right. exists point,successor,source_records.
   split;first exact Past. split;first exact Link. split;first exact SourceAge. split;first exact Earlier.
   destruct Activity as[Reset|[Redirect|Response]];[left;by left|left;by right|right].
   split;first exact Response.
   have[source_relay[source_q[source_seed[SourceFlow Fields]]]]:=IMFetchActualEpochTag.IMFetchActualEpochTag.actual_source choices reset_sample initial whole current records cache relay q seed old_id request point successor source_records Init Domain Run Flow At Past Link SourceAge(Nat.lt_le_incl _ _ Earlier).
   exists source_relay,source_q,source_seed. exact SourceFlow.
Qed.
Print Assumptions actual_latest_epoch.
End IMFetchLatestEpochResponse.
