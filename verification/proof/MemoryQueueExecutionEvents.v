From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution MemoryQueueFiniteSchedule MemoryQueueReferenceCountStep.
Module MemoryQueueExecutionEvents.
Definition snapshot {choices phase previous inputs states}(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event:=
 let ev:=MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)in
 MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.Event(MemoryQueueHistory.MemoryQueueHistory.normal ev)
 (MemoryQueueHistory.MemoryQueueHistory.normal ev&&MemoryQueueHistory.MemoryQueueHistory.enqueue ev)
 (MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Inductive history(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (initial:LoCircuit.LoCircuit.circuit_state)(whole:seq(seq(VarOrder.T*bits))):
 forall k older edge_inputs states,ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture->seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)->option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->seq MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event->Prop:=
| history_first:forall initial_inputs edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial edge_inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial whole states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole 0 states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None ->
 history q choices initial whole 0 initial edge_inputs states view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None[::]
| history_next:forall k older i0 s0 i1 s1 tokens stores entry labels cache query output(items:seq MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event)
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history q choices initial whole k older i0 s0 v0 tokens stores entry labels cache query output items ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial whole s1 ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output) ->
 history q choices initial whole k.+1 s0 i1 s1 v1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output)(items++[::snapshot q v1]).
Theorem projects_execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output items:
 history q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output items ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output.
Proof.
 move=> History. induction History as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 History IH Prefix NextHistory].
 - exact(EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_first _ _ _ _ _ _ _ _ First Prefix FirstHistory).
 - exact(EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_next q choices initial whole k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 IH Prefix NextHistory).
Qed.
Theorem execution_has_events q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output ->
 exists items,history q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output items.
Proof.
 move=> E. induction E as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E IH Prefix NextHistory].
 - exists[::]. exact(history_first _ _ _ _ _ _ _ _ First Prefix FirstHistory).
 - destruct IH as[items Events]. exists(items++[::snapshot q v1]).
   exact(history_next q choices initial whole k older i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 Events Prefix NextHistory).
Qed.
Theorem history_length q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output items:
 history q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output items ->List.length items=k.
Proof.
 move=> History. induction History as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 History IH Prefix NextHistory].
 - reflexivity.
 - rewrite List.app_length /= IH. exact(Nat.add_1_r k).
Qed.
Theorem history_label_count q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output items:
 history q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output items ->
 size labels=MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.count items(List.length items).
Proof.
 move=> History. induction History as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output items v0 v1 History IH Prefix NextHistory].
 - reflexivity.
 - have E:=projects_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ History.
   have H:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
   have P:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ H.
   have C:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ P.
   have Q:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ C.
   have Step:=MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.label_count_step q v0 v1 k tokens stores entry labels(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)Q.
   rewrite Step MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.append_count -IH.
   unfold snapshot,MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.advance.
   cbn[MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.normal MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.enqueue MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.ready].
   destruct(MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))),
   (MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))),
   (MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store v1));cbn;by rewrite -?addnE ?addn0 ?addn1.
Qed.
Print Assumptions execution_has_events.
Print Assumptions history_label_count.
End MemoryQueueExecutionEvents.
