From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryRequestPipelineTrace EXMemoryRequestPipelineOwner EXForwardFlushEquality EXMemoryPendingFlowExecution.
Module EXMemoryReportExecutionAncestor.
Record point(choices:LoFormalExpr.LoFormalExpr.invalid_choices):Type:=Point {
 cycle:nat; previous:LoCircuit.LoCircuit.circuit_state; inputs:seq(VarOrder.T*bits); states:LoCircuit.LoCircuit.circuit_state;
 actual:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous inputs states;
 tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens; stores:nat->option Store.t;
 entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture;
 labels:seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture);
 cache:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture;
 query:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture;
 output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture }.
Definition point_of {choices k older edge_inputs st}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs st)tok origin captured queued credit pending buffered:=
 @Point choices k older edge_inputs st view tok origin captured queued credit pending buffered.
Inductive link(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(initial:LoCircuit.LoCircuit.circuit_state)(whole:seq(seq(VarOrder.T*bits))):point choices->point choices->Prop:=
| link_next:forall k older i0 s0 i1 s1 tok origin captured queued credit pending buffered
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older i0 s0 v0 tok origin captured queued credit pending buffered ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial whole s1 ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k.+1 s1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)origin)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok captured)
 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok captured)queued)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tok credit)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tok pending)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)pending buffered) ->
 link q choices initial whole(point_of v0 tok origin captured queued credit pending buffered)
 (point_of v1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)origin)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok captured)
 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok captured)queued)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tok credit)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tok pending)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)pending buffered)).
Inductive ancestor(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(initial:LoCircuit.LoCircuit.circuit_state)(whole:seq(seq(VarOrder.T*bits))):nat->point choices->point choices->Prop:=
| here:forall p,ancestor q choices initial whole 0 p p
| earlier:forall n p middle last,link q choices initial whole p middle ->ancestor q choices initial whole n middle last ->ancestor q choices initial whole n.+1 p last.
Lemma compose q choices initial whole a b p middle last:
 ancestor q choices initial whole a p middle ->ancestor q choices initial whole b middle last ->ancestor q choices initial whole(Nat.add a b)p last.
Proof.
 move=> A. revert b last. induction A as[p|n p middle finish Link A IH];move=> b last B.
 - exact B.
 - exact(@earlier q choices initial whole(Nat.add n b)p middle last Link(IH b last B)).
Qed.
End EXMemoryReportExecutionAncestor.
