From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryAcceptedFlowPhase EXMemoryCacheRetainedOwnerRunExplicit EXMemoryReportAcceptedOrigin MemoryQueueFirstNoEnqueue.
Module EXMemoryAcceptedRequestOwner.
Theorem execution_accepted_cpu_credit q choices initial whole k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
Proof.
 move=> Execution Flow Accepted.
 destruct Execution as[initial_inputs edge_inputs states view Initialize Prefix History|k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Previous Prefix History].
 - have Empty:=MemoryQueueFirstNoEnqueue.MemoryQueueFirstNoEnqueue.first_enqueue_false q choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)edge_inputs states view Initialize.
   rewrite Empty in Accepted. discriminate Accepted.
 - have[Response[CPU Phase]]:=EXMemoryAcceptedFlowPhase.EXMemoryAcceptedFlowPhase.accepted_flow_phase q choices initial whole k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
   (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output)(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 v0 v1 History Flow Accepted.
   exact CPU.
Qed.
Theorem execution_accepted_payload q choices initial whole k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output captured:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output ->entry=Some captured ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured).
Proof.
 move=> Execution Entry Accepted.
 destruct Execution as[initial_inputs edge_inputs states view Initialize Prefix History|k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Previous Prefix History].
 - have Empty:=MemoryQueueFirstNoEnqueue.MemoryQueueFirstNoEnqueue.first_enqueue_false q choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)edge_inputs states view Initialize.
   rewrite Empty in Accepted. discriminate Accepted.
 - have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
   have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
   have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
   have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint _ _ _ _ _ _ _ _ Queue.
   have[actual[At Width]]:=EXMemoryReportAcceptedOrigin.EXMemoryReportAcceptedOrigin.accepted_labelled_payload q choices k.+1(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)v0 v1 Joint Accepted.
   rewrite Entry in At. injection At as Same. subst actual. exact Width.
Qed.
Theorem execute_accepted_request_owner q choices inputs initial sample samples future final actual:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 LoCircuit.LoCircuit.state_at[::]final=Some actual ->is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(LoCircuit.LoCircuit.current_values actual))=false ->
 exists past last_inputs tokens stores captured labels cache credit id issue,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(size samples))past last_inputs final,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)past last_inputs final view tokens stores(Some captured)labels cache None None /\
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)final tokens stores(Some captured)labels cache None None /\
 cache=Some credit /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some id /\ stores id=Some issue /\
 id<EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle credit /\ EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle credit<size samples /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle captured<=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle credit /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit captured /\
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q)(LoCircuit.LoCircuit.current_values actual)=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured).
Proof.
 move=> Whole Initialize Along Run Root Accepted.
 have[past[last_inputs[tokens[stores[entry[labels[cache[query[output[view[Execution[History[Flow Retained]]]]]]]]]]]]]:=EXMemoryCacheRetainedOwnerRunExplicit.EXMemoryCacheRetainedOwnerRunExplicit.execute_prefix_cache_owner q choices inputs initial sample samples future final Whole Initialize Along Run.
 have Same:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Same. injection Same as Same. subst actual.
 have CPU:=execution_accepted_cpu_credit q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)past last_inputs final view tokens stores entry labels cache query output Execution Flow Accepted.
 destruct CPU as[credit[At Chosen]].
 have[captured[id[issue[Entry[Token[Recorded[IssueAge[CreditAge[CaptureAge Origin]]]]]]]]]:=Retained credit At Chosen.
 have CPU:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
 { exists credit. exact(conj At Chosen). }
 have[Inner[Query[Output Flag]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow)CPU.
 have Payload:=execution_accepted_payload q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)past last_inputs final view tokens stores entry labels cache query output captured Execution Entry Accepted.
 subst entry query output.
 exists past,last_inputs,tokens,stores,captured,labels,cache,credit,id,issue,view.
 exact(conj Execution(conj History(conj At(conj Token(conj Recorded(conj IssueAge(conj CreditAge(conj CaptureAge(conj Origin Payload))))))))).
Qed.
Print Assumptions execution_accepted_cpu_credit.
Print Assumptions execution_accepted_payload.
Print Assumptions execute_accepted_request_owner.
End EXMemoryAcceptedRequestOwner.
