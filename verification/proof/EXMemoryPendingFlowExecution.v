From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingNoQueryFlowStep EXMemoryPendingActiveQueryFlowStep EXMemoryPendingQueryLsuSource EXMemoryPendingControlInitial.
Module EXMemoryPendingFlowExecution.
Definition query_window choices phase previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)(query:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture):Prop :=
 forall c,query=Some c ->exists p0 p1 older i0 s0 i1,
 exists before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0,
 exists prev:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 previous,
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store prev)=from_nat 3 1.
Definition prefix_execution choices initial whole states:Prop:=exists sample samples future,
 whole=(sample::samples)++future /\ LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states.
Inductive execution(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (initial:LoCircuit.LoCircuit.circuit_state)(whole:seq(seq(VarOrder.T*bits))):
 forall k older edge_inputs states,ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture->seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)->option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->Prop:=
| execution_first:forall initial_inputs edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial edge_inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 prefix_execution choices initial whole states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole 0 states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None ->
 execution q choices initial whole 0 initial edge_inputs states view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None
| execution_next:forall k older i0 s0 i1 s1 tokens stores entry labels cache query output
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 execution q choices initial whole k older i0 s0 v0 tokens stores entry labels cache query output ->
 prefix_execution choices initial whole s1 ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output) ->
 execution q choices initial whole k.+1 s0 i1 s1 v1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output).
Theorem projects_trace q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output:
 execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output.
Proof. move=> E. destruct E;assumption. Qed.
Theorem advance_query_window q choices inputs initial k older edge_inputs states tokens stores entry labels cache query output
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states) after_inputs after_states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states after_inputs after_states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 query_window choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states after_inputs after_states after(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query).
Proof.
 move=> Initialize Along E Old c Recorded.
 have History:=projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have FU:=EXMemoryPendingQueryLsuSource.EXMemoryPendingQueryLsuSource.surviving_query_has_lsu_source q choices inputs initial k states tokens stores entry labels cache query output (LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs view c Initialize Along History Old Recorded.
 destruct E as[initial_inputs edge_inputs states view First Prefix FirstHistory|k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix NextHistory].
 - have[_[Empty _]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_ghosts_remain_empty choices initial_inputs initial 0 edge_inputs states view First.
   rewrite Empty in Recorded. discriminate Recorded.
 - exists (LoFormalExpr.LoFormalExpr.Cycle k),(LoFormalExpr.LoFormalExpr.Cycle k.+1),older,i0,s0,i1,v0,v1. exact FU.
Qed.
Theorem execution_preserves_flow q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output /\ query_window choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states view query.
Proof.
 move=> Initialize Along E.
 induction E as[initial_inputs edge_inputs states view First Prefix FirstHistory|k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E IH Prefix History].
 - split.
   + exact(EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.first_flow choices initial_inputs initial 0 edge_inputs states view First).
   + move=> c At. discriminate At.
 - have[Old Window]:=IH.
   have OldHistory:=projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
   have NextWindow:=advance_query_window q choices inputs initial k older i0 s0 tokens stores entry labels cache query output v0 i1 s1 v1 Initialize Along E Old.
   have OldPrefix:prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)s0.
   { destruct E;assumption. }
   destruct OldPrefix as[sample[samples[future[Whole Run]]]].
   split;last exact NextWindow.
   destruct query as[c|]eqn:Query.
   + have[p0[p1[past[pi0[ps0[pi1[before[prev FU]]]]]]]]:=Window c(erefl _).
     exact(EXMemoryPendingActiveQueryFlowStep.EXMemoryPendingActiveQueryFlowStep.active_query_preserves_flow q choices inputs initial sample samples future k s0 tokens stores entry labels cache(Some c)output p0 p1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)past pi0 ps0 pi1 older i0 i1 s1 before prev v0 v1 c Whole Initialize Along Run OldHistory Old(erefl _)FU).
   + exact(EXMemoryPendingNoQueryFlowStep.EXMemoryPendingNoQueryFlowStep.no_query_preserves_flow q choices inputs initial sample samples future k s0 tokens stores entry labels cache None output(LoFormalExpr.LoFormalExpr.Cycle k)older i0(LoFormalExpr.LoFormalExpr.Cycle k.+1)i1 s1 v0 v1 Whole Initialize Along Run OldHistory Old(erefl _)).
Qed.
Print Assumptions advance_query_window.
Print Assumptions execution_preserves_flow.
End EXMemoryPendingFlowExecution.
