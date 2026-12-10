From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CachePendingFlagOriginSpan CacheCPUFireEnqueue.
Module CacheCompletionCancelHistory.
Module O:=CachePendingFlagOriginSpan.CachePendingFlagOriginSpan.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Definition completion_event(store:Store.t):Prop:=O.flush_event store \/
 is_zero(Store.acc 51613%num store)=false \/Store.acc 48096%num store=[::true].
Lemma witness_map choices initial whole first current event:
 (forall store,event store ->completion_event store) ->
 O.witnessed choices initial whole first current event ->
 O.witnessed choices initial whole first current completion_event.
Proof.
 move=>Map[edge[successor[records[Prefix[Run[Link[Suffix Event]]]]]]].
 exists edge,successor,records. exact(conj Prefix(conj Run(conj Link(conj Suffix(Map _ Event))))).
Qed.
Theorem actual_no_enqueue_return choices initial whole idle first current records:
 S.execution choices initial whole idle records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole idle first ->
 Store.acc 5591%num(A.lane_store(P.actual choices idle))=zeros 3 ->
 W.segment choices initial whole first current ->
 Store.acc 5591%num(A.lane_store(P.actual choices current))=from_nat 3 5 ->
 Store.acc 5591%num(C.next_registers(V.view_state(P.actual choices current)))=zeros 3 ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=true ->
 is_zero(Store.acc 157%num(A.lane_store(P.actual choices current)))=false \/
 is_zero(Store.acc 51613%num(A.lane_store(P.actual choices current)))=false \/
 O.witnessed choices initial whole first current completion_event.
Proof.
 move=>Run Link Idle Segment State Next NoEnqueue.
 have[NeedOrigin AlreadyOrigin]:=O.after_idle_causes choices initial whole idle first current records Run Link Idle Segment.
 have[Reset|[Need|[Already|Flush]]]:=CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.actual_cause(P.actual choices current)State Next NoEnqueue.
 - by left.
 - right;right. apply(witness_map choices initial whole first current O.flush_event);last exact(NeedOrigin Need).
   by move=>store Cause;left.
 - right;right.
   have[edge[successor[oldrecords[Prefix[Past[Step[Suffix Fire]]]]]]]:=AlreadyOrigin Already.
   destruct Fire as[Ready Response].
   have[Enqueue|Flush]:=CacheCPUFireEnqueue.CacheCPUFireEnqueue.actual_fire_or_flush(P.actual choices edge)Ready Response.
   + exists edge,successor,oldrecords. split;first exact Prefix. split;first exact Past. split;first exact Step. split;first exact Suffix.
     by right;right.
   + exists edge,successor,oldrecords. split;first exact Prefix. split;first exact Past. split;first exact Step. split;first exact Suffix.
     by right;left.
 - by right;left.
Qed.
Print Assumptions actual_no_enqueue_return.
End CacheCompletionCancelHistory.
