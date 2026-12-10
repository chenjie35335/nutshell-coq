From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowOwner EXMemoryReportQueuedLegal EXMemoryReportQueueOrderedHead.
Module EXMemoryTraceQueueLegal.
Theorem same_queue_history q choices initial whole k states tokens stores entry labels cache query output:
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels.
Proof.
 move=> History.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 exact(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache).
Qed.
Theorem same_trace_labels_reached q choices initial whole k states tokens stores entry labels cache query output:
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryReportQueueExecution.EXMemoryReportQueueExecution.labels_reached choices initial whole labels.
Proof.
 move=> History. induction History as
 [initial_inputs k inputs states view Initialize Evaluate Reached
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate Reached].
 - constructor.
 - have Captures:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History.
   have Current:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   have Next:=EXMemoryReportJointExecution.EXMemoryReportJointExecution.advance_reached choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry Captures Current.
   apply EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.advance_forall;first exact IH.
   move=> Enqueue. exact Next.
Qed.
Theorem same_trace_legal_labels q choices inputs initial k states tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 forall e,List.In(Some e)labels ->EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores e.
Proof.
 move=> Initialize Along History e Member.
 have Queue:=same_queue_history _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member q choices k states tokens stores entry labels e Queue Member.
 have Labels:=same_trace_labels_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have All:=proj1(List.Forall_forall(EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))labels)Labels.
 have Reached:=All(Some e)Member e erefl.
 have Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)++[::]by rewrite cats0.
 exact(EXMemoryReportQueuedLegal.EXMemoryReportQueuedLegal.witnessed_capture_legal_payload choices inputs initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)[::]stores e Whole Initialize Along Witness Reached).
Qed.
Theorem nonempty_same_trace_legal_head q choices inputs initial k p0 p1 older i0 previous i1 states tokens stores entry labels cache query output enq deq full
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices p1 1[::lo_module_0]0%num[::]previous i1 false=Some states ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::enq] ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::deq] ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::full] ->
 MemoryQueueOccupancy.MemoryQueueOccupancy.empty enq deq full=false ->
 exists captured tail,labels=Some captured::tail /\ EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores captured /\
 Store.acc(MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q))(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured).
Proof.
 move=> Initialize Along History Evaluate Ve Vd Vf Nonempty.
 have Queue:=same_queue_history _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[captured[tail[First Width]]]:=EXMemoryReportQueueOrderedHead.EXMemoryReportQueueOrderedHead.nonempty_ordered_same_history_head q choices k p0 p1 older i0 previous i1 states tokens stores entry labels enq deq full before after Queue Evaluate Ve Vd Vf Nonempty.
 have Member:List.In(Some captured)labels by rewrite First;left.
 have Legal:=same_trace_legal_labels q choices inputs initial k previous tokens stores entry labels cache query output Initialize Along History captured Member.
 exists captured,tail. exact(conj First(conj Legal Width)).
Qed.
Print Assumptions same_trace_legal_labels.
Print Assumptions nonempty_same_trace_legal_head.
End EXMemoryTraceQueueLegal.
