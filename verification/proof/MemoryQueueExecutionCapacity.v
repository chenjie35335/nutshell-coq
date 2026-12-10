From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryQueueExecutionCooldown.
Module MemoryQueueExecutionCapacity.
(* Actual cooldown is discharged here. The remaining reference/reset deadline
   is a proof obligation, not an assumption added to NutCore.v. *)
Theorem history_bound q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 MemoryQueueEventCapacity.MemoryQueueEventCapacity.deadline items ->size labels<=1.
Proof.
 move=> Events Deadline.
 exact(MemoryQueueEventCapacity.MemoryQueueEventCapacity.history_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events(MemoryQueueExecutionCooldown.MemoryQueueExecutionCooldown.history_cooldown _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events)Deadline).
Qed.
Theorem pending_not_full q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 MemoryQueueEventCapacity.MemoryQueueEventCapacity.deadline items ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.actual_full q(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
Proof.
 move=> Events Deadline Mode.
 exact(MemoryQueueEventCapacity.MemoryQueueEventCapacity.pending_not_full _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events(MemoryQueueExecutionCooldown.MemoryQueueExecutionCooldown.history_cooldown _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events)Deadline Mode).
Qed.
Theorem pending_input_singleton q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 MemoryQueueEventCapacity.MemoryQueueEventCapacity.deadline items ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->labels=[::entry].
Proof.
 move=> Events Deadline Mode Normal Input.
 exact(MemoryQueueEventCapacity.MemoryQueueEventCapacity.pending_input_singleton _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events(MemoryQueueExecutionCooldown.MemoryQueueExecutionCooldown.history_cooldown _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events)Deadline Mode Normal Input).
Qed.
Theorem pending_input_accepted q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 MemoryQueueEventCapacity.MemoryQueueEventCapacity.deadline items ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Events Deadline Mode Input. have Full:=pending_not_full _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events Deadline Mode.
 destruct Events as[initial_inputs inputs states view First Prefix FirstHistory
 |n old i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 Events Prefix NextHistory].
 - have[_[Idle Rest]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control _ _ _ _ _ _ view First. rewrite Idle in Mode. discriminate Mode.
 - have[e[d[f[iv[Ve[Vd[Vf[Vi[Enqueue Dequeue]]]]]]]]]:=MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.actual_controls q v0 v1.
   unfold MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.actual_full in Full. rewrite Ve Vd Vf in Full.
   change(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f=false)in Full.
   rewrite Input in Vi. injection Vi as Same. subst iv. rewrite Full in Enqueue. cbn in Enqueue.
   exact(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero _ Enqueue).
Qed.
Print Assumptions pending_not_full.
Print Assumptions pending_input_singleton.
Print Assumptions pending_input_accepted.
End MemoryQueueExecutionCapacity.
