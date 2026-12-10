From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CacheFakePendingFlagLinkedCauses IBFWaitingFirstConsumer.
Module CachePendingFlagOriginSpan.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Flag:=CacheFakePendingFlagLinkedCauses.CacheFakePendingFlagLinkedCauses.
Definition hot choices(point:P.point choices)id:=is_zero(Store.acc id(A.lane_store(P.actual choices point)))=false.
Definition flush_event(store:Store.t):Prop:=is_zero(extract 0 0(Store.acc 140%num store))=false.
Definition fire_event(store:Store.t):Prop:=is_zero(Store.acc 142%num store)=false /\is_zero(Store.acc 185%num store)=false.
Definition witnessed choices initial whole first current(event:Store.t->Prop):Prop:=
 exists edge successor records,W.segment choices initial whole first edge /\
 S.execution choices initial whole edge records /\
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole edge successor /\
 W.segment choices initial whole successor current /\event(A.lane_store(P.actual choices edge)).
Lemma hot_origin choices initial whole id event first current:
 (forall before after records,S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 hot choices after id ->hot choices before id \/event(A.lane_store(P.actual choices before))) ->
 W.segment choices initial whole first current ->
 is_zero(Store.acc id(A.lane_store(P.actual choices first)))=true ->hot choices current id ->
 witnessed choices initial whole first current event.
Proof.
 move=>Cause Segment. induction Segment as[current records Execution|first before after records Segment IH Execution Link Eval];move=>Zero Hot.
 - rewrite/hot Zero in Hot. discriminate Hot.
 - destruct(Cause before after records Execution Link Hot)as[Old|New].
   + have[edge[successor[oldrecords[Prefix[Past[Step[Suffix Event]]]]]]]:=IH Zero Old.
     exists edge,successor,oldrecords. split;first exact Prefix. split;first exact Past. split;first exact Step.
     split;last exact Event. exact(W.followed choices initial whole successor before after records Suffix Execution Link Eval).
   + exists before,after,records. split;first exact Segment. split;first exact Execution. split;first exact Link.
     exact(conj(W.segment_here choices initial whole after _ (S.next choices initial whole before after records Execution Link Eval))New).
Qed.
Theorem actual_need_origin choices initial whole first current:
 W.segment choices initial whole first current ->
 is_zero(Store.acc 5587%num(A.lane_store(P.actual choices first)))=true ->hot choices current 5587%num ->
 witnessed choices initial whole first current flush_event.
Proof.
 apply(hot_origin choices initial whole 5587%num flush_event first current).
 exact(Flag.actual_need_cause choices initial whole).
Qed.
Theorem actual_already_origin choices initial whole first current:
 W.segment choices initial whole first current ->
 is_zero(Store.acc 5585%num(A.lane_store(P.actual choices first)))=true ->hot choices current 5585%num ->
 witnessed choices initial whole first current fire_event.
Proof.
 apply(hot_origin choices initial whole 5585%num fire_event first current).
 exact(Flag.actual_already_cause choices initial whole).
Qed.
Theorem after_idle_causes choices initial whole idle first current records:
 S.execution choices initial whole idle records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole idle first ->
 Store.acc 5591%num(A.lane_store(P.actual choices idle))=zeros 3 ->
 W.segment choices initial whole first current ->
 (hot choices current 5587%num ->witnessed choices initial whole first current flush_event) /\
 (hot choices current 5585%num ->witnessed choices initial whole first current fire_event).
Proof.
 move=>Run Link Idle Segment. have[Need Already]:=Flag.actual_idle_clear choices initial whole idle first records Run Link Idle.
 split.
 - apply(actual_need_origin choices initial whole first current Segment). by rewrite Need.
 - apply(actual_already_origin choices initial whole first current Segment). by rewrite Already.
Qed.
Print Assumptions after_idle_causes.
End CachePendingFlagOriginSpan.
