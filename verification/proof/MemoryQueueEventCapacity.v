From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryQueueExecutionEvents.
Module MemoryQueueEventCapacity.
(* Scheduling predicates are obligations of the actual-event instantiation.
   They do not modify the generated model or assume a queue bound/head. *)
Definition cooldown(items:seq MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event):Prop:=
 forall t j,Nat.lt t(List.length items) ->Nat.lt j(List.length items) ->
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at items t=true ->Nat.lt t j ->Nat.le j(Nat.add t 3) ->
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at items j=false.
Definition deadline(items:seq MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event):Prop:=
 forall t,Nat.lt(Nat.add t 3)(List.length items) ->MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at items t=true ->
 orb(orb(MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal_at items)(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready_at items)(Nat.add t 1))
 (MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal_at items)(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready_at items)(Nat.add t 2)))
 (MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal_at items)(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready_at items)(Nat.add t 3))=true.
Lemma count_append_prefix items event:
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.count(items++[::event])(List.length items)=MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.count items(List.length items).
Proof.
 unfold MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.count. apply MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.counts_ext.
 move=> j Bound. unfold MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at.
 rewrite(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.nth_prefix _ MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.padding items[::event]j Bound). repeat split;reflexivity.
Qed.
Lemma same_queue q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels.
Proof.
 move=> Events. have E:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.projects_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
 have H:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have P:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ H.
 have C:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ P.
 exact(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ C).
Qed.
Theorem history_bound q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->cooldown items ->deadline items ->size labels<=1.
Proof.
 move=> Events Cooldown Deadline. apply/leP.
 rewrite(MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_label_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events).
 exact(proj2(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.finite_scheduled_capacity items Cooldown Deadline(List.length items))).
Qed.
Theorem pending_not_full q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->cooldown items ->deadline items ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.actual_full q(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
Proof.
 move=> Events Cooldown Deadline Mode.
 have All:=MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.finite_scheduled_capacity items Cooldown Deadline.
 destruct Events as[initial_inputs inputs states view First Prefix FirstHistory
 |n older i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 Events Prefix NextHistory].
 - have[_[Idle Rest]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control _ _ _ _ _ _ view First. rewrite Idle in Mode. discriminate Mode.
 - have Bound:=proj2(All(List.length items)). rewrite count_append_prefix in Bound.
   have Size:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_label_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
   rewrite -Size in Bound. have Small:size labels<=1. { apply/leP. exact Bound. }
   have Queue:=same_queue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
   exact(MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.one_label_not_full q v0 v1 n tokens stores entry labels Queue Small).
Qed.
Theorem pending_input_singleton q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->cooldown items ->deadline items ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->labels=[::entry].
Proof.
 move=> Events Cooldown Deadline Mode Normal Input.
 have All:=MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.finite_scheduled_capacity items Cooldown Deadline.
 destruct Events as[initial_inputs inputs states view First Prefix FirstHistory
 |n older i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 Events Prefix NextHistory].
 - have[_[Idle Rest]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control _ _ _ _ _ _ view First. rewrite Idle in Mode. discriminate Mode.
 - have Bound:=proj2(All(List.length items)). rewrite count_append_prefix in Bound.
   have Size:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_label_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
   rewrite -Size in Bound. have Small:size labels<=1. { apply/leP. exact Bound. }
   have Queue:=same_queue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
   have Enqueue:=MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.one_label_enqueue_matches_input q v0 v1 n tokens stores entry labels Queue Small.
   rewrite Input in Enqueue. change(MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=true)in Enqueue.
   have Effective:MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at(items++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v1])(List.length items)=true.
   { unfold MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at.
     rewrite MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.nth_boundary.
     unfold MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot. cbn[MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue]. by rewrite Normal Enqueue. }
   have Zero:=proj1(All(List.length items))Effective. rewrite count_append_prefix -Size in Zero.
   have Empty:labels=[::].
   { destruct labels as[|x rest];first reflexivity. discriminate Zero. }
   unfold EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels.
   rewrite Normal Enqueue Empty. by destruct(MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))).
Qed.
Print Assumptions history_bound.
Print Assumptions pending_not_full.
Print Assumptions pending_input_singleton.
End MemoryQueueEventCapacity.
