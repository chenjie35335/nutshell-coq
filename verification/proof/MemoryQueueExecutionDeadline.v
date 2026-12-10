From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryQueueExecutionWindow MemoryQueueEventCapacity.
Module MemoryQueueExecutionDeadline.
Definition physical_drain {choices phase previous inputs states}(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):bool:=
 ~~MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) || MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store view).
(* This is an intermediate physical obligation, not an environment assumption.
   The three successor ghost states are definitionally the exact advances. *)
Definition local_window_deadline(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(initial:LoCircuit.LoCircuit.circuit_state)(whole:seq(seq(VarOrder.T*bits))):Prop:=
 forall n older i0 s0 i1 s1 i2 s2 i3 s3
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n.+1)s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n.+2)s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n.+3)s2 i3 s3)
 tokens stores entry labels cache query output,
 let t1:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens n(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens in
 let m1:=EXFunctionHistory.EXFunctionHistory.record_issue n(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores in
 let e1:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance n(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry in
 let l1:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))e1 labels in
 let c1:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance n(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache in
 let q1:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query n(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query in
 let o1:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output in
 let t2:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens n.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)t1 in
 let m2:=EXFunctionHistory.EXFunctionHistory.record_issue n.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)m1 in
 let e2:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance n.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)t1 e1 in
 let l2:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2))e2 l1 in
 let c2:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance n.+1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)t1 c1 in
 let q2:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query n.+1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)t1 q1 in
 let o2:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)q1 o1 in
 let t3:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens n.+1.+1(ActualRegisterLane.ActualRegisterLane.lane_store v2)t2 in
 let m3:=EXFunctionHistory.EXFunctionHistory.record_issue n.+1.+1(ActualRegisterLane.ActualRegisterLane.lane_store v2)m2 in
 let e3:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance n.+1.+1(ActualRegisterLane.ActualRegisterLane.lane_store v2)t2 e2 in
 let l3:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v3))e3 l2 in
 let c3:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance n.+1.+1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)t2 c2 in
 let q3:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query n.+1.+1(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)t2 q2 in
 let o3:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)q2 o2 in
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole n older i0 s0 v0 tokens stores entry labels cache query output ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole n.+1 s0 i1 s1 v1 t1 m1 e1 l1 c1 q1 o1 ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole n.+1.+1 s1 i2 s2 v2 t2 m2 e2 l2 c2 q2 o2 ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole n.+1.+1.+1 s2 i3 s3 v3 t3 m3 e3 l3 c3 q3 o3 ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))=true ->
 (physical_drain q v1 || physical_drain q v2 || physical_drain q v3)=true.
Lemma event_prefix xs ys j:Nat.lt j(List.length xs) ->
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at(xs++ys)j=MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at xs j.
Proof.
 move=> Bound. unfold MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at.
 exact(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.nth_prefix _ MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.padding xs ys j Bound).
Qed.
Lemma event_boundary xs ev:
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at(xs++[::ev])(List.length xs)=ev.
Proof. exact(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.nth_boundary _ MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.padding xs ev). Qed.
Definition three_drains items t:=
 MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal_at items)(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready_at items)(Nat.add t 1) ||
 MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal_at items)(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready_at items)(Nat.add t 2) ||
 MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal_at items)(MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready_at items)(Nat.add t 3).
Theorem window_at_end q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 local_window_deadline q choices initial whole ->forall t,k=Nat.add t 4 ->
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at items t=true ->three_drains items t=true.
Proof.
 move=> Events Local t End Accepted.
 have E3:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.projects_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
 destruct Events as[initial_inputs inputs states view First Prefix FirstHistory
 |n2 old2 i2 s2 i3 s3 tok2 map2 ent2 lab2 cache2 query2 out2 xs2 v2 v3 H2 Prefix3 Trace3];first lia.
 have E2:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.projects_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H2.
 destruct H2 as[initial_inputs inputs states view First Prefix FirstHistory
 |n1 old1 i1 s1 j2 t2 tok1 map1 ent1 lab1 cache1 query1 out1 xs1 v1 u2 H1 Prefix2 Trace2];first lia.
 have E1:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.projects_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1.
 destruct H1 as[initial_inputs inputs states view First Prefix FirstHistory
 |n old i0 s0 j1 t1 tok0 map0 ent0 lab0 cache0 query0 out0 xs0 v0 u1 H0 Prefix1 Trace1];first lia.
 have E0:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.projects_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0.
 have L0:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0.
 have Positive:Nat.lt 0 n by lia.
 have Index:t=Nat.pred n by lia.
 have B0:Nat.lt t(List.length xs0) by rewrite L0;lia.
 have B1:Nat.lt t(List.length(xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1]))by rewrite List.app_length /= L0;lia.
 have B2:Nat.lt t(List.length((xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2]))by rewrite !List.app_length /= L0;lia.
 unfold MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue_at in Accepted.
 rewrite(event_prefix _ _ t B2)(event_prefix _ _ t B1)(event_prefix _ _ t B0)Index in Accepted.
 rewrite(MemoryQueueExecutionCooldown.MemoryQueueExecutionCooldown.history_last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 Positive)in Accepted.
 have Raw:=MemoryQueueExecutionCooldown.MemoryQueueExecutionCooldown.snapshot_active q _ _ _ _ _ v0 Accepted.
 have Normal:MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))=true.
 { unfold MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot in Accepted. move/andP:Accepted=>[Normal _]. exact Normal. }
 have Progress:=Local n old i0 s0 j1 t1 j2 t2 i3 s3 v0 u1 u2 v3 tok0 map0 ent0 lab0 cache0 query0 out0 E0 E1 E2 E3 Raw Normal.
 have I1:Nat.add t 1=List.length xs0 by rewrite L0;lia.
 have I2:Nat.add t 2=List.length(xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])by rewrite List.app_length /= L0;lia.
 have I3:Nat.add t 3=List.length((xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2])by rewrite !List.app_length /= L0;lia.
 have P11:Nat.lt(Nat.add t 1)(List.length((xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2]))by rewrite !List.app_length /= L0;lia.
 have P12:Nat.lt(Nat.add t 1)(List.length(xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1]))by rewrite List.app_length /= L0;lia.
 have P21:Nat.lt(Nat.add t 2)(List.length((xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2]))by rewrite !List.app_length /= L0;lia.
 have A1:MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at(((xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v3])(Nat.add t 1)=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1.
 { rewrite(event_prefix _ _ (Nat.add t 1) P11)(event_prefix _ _ (Nat.add t 1) P12) I1 event_boundary. reflexivity. }
 have A2:MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at(((xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v3])(Nat.add t 2)=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2.
 { rewrite(event_prefix _ _ (Nat.add t 2) P21) I2 event_boundary. reflexivity. }
 have A3:MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event_at(((xs0++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u1])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q u2])++[::MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v3])(Nat.add t 3)=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.snapshot q v3.
 { rewrite I3 event_boundary. reflexivity. }
 unfold three_drains,MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready_at.
 rewrite A1 A2 A3. exact Progress.
Qed.
Theorem history_deadline q choices initial whole k older inputs states view tokens stores entry labels cache query output items:
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial whole k older inputs states view tokens stores entry labels cache query output items ->
 local_window_deadline q choices initial whole ->MemoryQueueEventCapacity.MemoryQueueEventCapacity.deadline items.
Proof.
 move=> Events Local t Bound Accepted.
 have Length:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events.
 have Earlier:Nat.le(Nat.add t 4)k by rewrite -Length;lia.
 destruct(MemoryQueueExecutionPrefix.MemoryQueueExecutionPrefix.history_ancestor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events(Nat.add t 4)Earlier)as[prefix[suffix[previous[sample[past[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pv[Parts Path]]]]]]]]]]]]]].
 have PrefixLength:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path.
 have Inside:Nat.lt t(List.length prefix)by rewrite PrefixLength;lia.
 rewrite Parts(MemoryQueueExecutionCooldown.MemoryQueueExecutionCooldown.enqueue_prefix prefix suffix t Inside)in Accepted.
 have Progress:=window_at_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Local t Logic.eq_refl Accepted.
 change(three_drains items t=true).
 unfold three_drains,MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal_at,MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready_at in Progress|-*.
 rewrite Parts(event_prefix prefix suffix(Nat.add t 1)ltac:(rewrite PrefixLength;lia))(event_prefix prefix suffix(Nat.add t 2)ltac:(rewrite PrefixLength;lia))(event_prefix prefix suffix(Nat.add t 3)ltac:(rewrite PrefixLength;lia)). exact Progress.
Qed.
Print Assumptions history_deadline.
End MemoryQueueExecutionDeadline.
