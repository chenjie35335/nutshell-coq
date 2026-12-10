From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMAcceptedResponseReturn CacheFirstIdleReturnSegment.
Module IMAcceptedRequestEpochActivity.
Module O:=CachePendingFlagOriginSpan.CachePendingFlagOriginSpan.
Module H:=IMAcceptedResponseReturn.IMAcceptedResponseReturn.
Module K:=CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Definition activity(store:Store.t):Prop:=is_zero(Store.acc 157%num store)=false \/
 is_zero(Store.acc 46584%num store)=false \/is_zero(Store.acc 48096%num store)=false.
Definition prior_activity choices initial whole first current:Prop:=
 exists edge successor records,W.segment choices initial whole first edge /\S.execution choices initial whole edge records /\
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole edge successor /\
 Nat.lt(P.cycle choices edge)(P.cycle choices current) /\activity(A.lane_store(P.actual choices edge)).
Lemma segment_cycle choices initial whole first current:
 W.segment choices initial whole first current ->Nat.le(P.cycle choices first)(P.cycle choices current).
Proof.
 move=>Segment. induction Segment as[current records Run|first before after records Segment IH Run Link Eval];first lia.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link. rewrite Cycle. lia.
Qed.
Lemma event_prior choices initial whole first before current:
 O.witnessed choices initial whole first before H.redirect_or_response ->
 Nat.le(P.cycle choices before)(P.cycle choices current) ->
 prior_activity choices initial whole first current.
Proof.
 move=>[edge[successor[records[Prefix[Run[Link[Suffix Event]]]]]]]Bound.
 have Tail:=segment_cycle _ _ _ _ _ Suffix.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
 exists edge,successor,records. split;first exact Prefix. split;first exact Run. split;first exact Link.
 split;first lia. destruct Event as[Redirect|Response];[by right;left|right;right;by rewrite Response].
Qed.
Theorem nonidle_return_activity choices reset_sample initial whole request first current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole request records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole request first ->
 IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted(A.lane_store(P.actual choices request)) ->
 W.segment choices initial whole first current ->~K.idle choices first ->K.idle choices current ->
 prior_activity choices initial whole first current.
Proof.
 move=>Init Domain Run Link Accepted Segment NonIdle Idle.
 have[edge[successor[oldrecords[Prefix[Past[Step[Suffix[NextIdle Cause]]]]]]]]:=K.actual_return_cause choices initial whole first current Segment NonIdle Idle.
 have Tail:=segment_cycle _ _ _ _ _ Suffix.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Step.
 have Earlier:Nat.lt(P.cycle choices edge)(P.cycle choices current)by lia.
 have Here:activity(A.lane_store(P.actual choices edge)) ->prior_activity choices initial whole first current.
 { move=>Event. exists edge,successor,oldrecords. exact(conj Prefix(conj Past(conj Step(conj Earlier Event)))). }
 destruct Cause as[Reset|WaitResp];first by apply Here;left.
 case Enqueue:(is_zero(Store.acc 48096%num(A.lane_store(P.actual choices edge))));last by apply Here;right;right.
 have Next:Store.acc 5591%num(C.next_registers(V.view_state(P.actual choices edge)))=zeros 3.
 { rewrite -(K.state_carry choices initial whole edge successor Step). exact NextIdle. }
 have[Reset|[Redirect|Event]]:=H.actual_return choices reset_sample initial whole request first edge records Init Domain Run Link Accepted Prefix WaitResp Next Enqueue.
 - by apply Here;left.
 - by apply Here;right;left.
 - apply(event_prior choices initial whole first edge current Event). lia.
Qed.
Print Assumptions nonidle_return_activity.
End IMAcceptedRequestEpochActivity.
