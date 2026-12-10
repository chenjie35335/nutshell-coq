From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution DUTMemoryRequestPipelineSuccessfulNoFault DUTMemoryRequestPipelineControl DUTLSUPFRoute.
From NutProof Require EXMemoryPendingMissNoHit DUTMemoryWalkerMissPredecessor DUTMemoryQueryCaptureIdle EXMemorySurvivingQueryHitHold EXMemorySurvivingQueryADHold DUTMemoryQueryADPredecessor.
From NutProof Require DUTMemoryDirectLaunchRun DUTMemoryQueryEmptyIdleStep DUTLSURequestIdleState.
From NutProof Require EXMemoryDirectLaunchFaultStep CSRRetainedPageFaultMissQuery CSRRetainedPageFaultQueryWords CSRPageFaultPredecessorReturn CSRPageFaultReturnMath.
From NutProof Require EXMemoryQueryEmptyFaultGlobal EXMemoryCacheRetainedOwnerStepExplicit DUTMemoryCacheControl DUTMemoryCPURequestRoute EXMemoryBackendRequestClient.
From NutProof Require EXMemoryCPUCacheFaultGlobal.
From NutProof Require EXMemoryCacheRetainedOwnerExplicit EXMemoryPendingReportFlags EXMemoryReportJointKinds DUTMemoryReportFlags DUTMemoryReportQueueView MemoryQueueControlEdge DUTLSUResponseRoute.
From NutProof Require EXMemoryBackendReportReceipt MemoryQueueExactCapacity.
Module EXMemoryBackendQueueCapacity.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem backend_queue_transition q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists credit e id issue,
 cache=Some credit /\entry=Some e /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\stores id=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit e /\
 (EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.queue_of_write(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)=q ->
 exists n old i0 s0 ptokens pstores pentry oldlabels pcache pquery poutput,
 exists before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)old i0 s0,
 k=n.+1 /\
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n old i0 s0 before ptokens pstores pentry oldlabels pcache pquery poutput /\
 size oldlabels<=2 /\
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(size oldlabels<2) /\
 labels=(if MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) then
 (if MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))then behead oldlabels else oldlabels)++(if size oldlabels<2 then[::Some e]else[::])else[::])).
Proof.
 move=>Initialize Along E Backend.
 have[credit[e[id[issue[Cache[Entry[Token[Recorded[Origin[Selected PF]]]]]]]]]]:=EXMemoryBackendReportReceipt.EXMemoryBackendReportReceipt.backend_report_same_retained_instruction q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Backend.
 exists credit,e,id,issue. split;first exact Cache. split;first exact Entry. split;first exact Token. split;first exact Recorded. split;first exact Origin.
 move=>Kind.
 have Input:Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite -Kind. exact Selected. }
 destruct E as[initial_inputs first_inputs first_states first_view First Prefix FirstHistory|n old i0 s0 i1 s1 ptokens pstores pentry oldlabels pcache pquery poutput v0 v1 Prior Prefix NextHistory].
 - discriminate Cache.
 - have H:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n old i0 s0 v0 ptokens pstores pentry oldlabels pcache pquery poutput Prior.
   have P:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n s0 ptokens pstores pentry oldlabels pcache pquery poutput H.
   have C:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache q choices n s0 ptokens pstores pentry oldlabels pcache pquery poutput P.
   have Q:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue q choices n s0 ptokens pstores pentry oldlabels pcache C.
   have Bound:=MemoryQueueExactCapacity.MemoryQueueExactCapacity.history_depth_two q choices n s0 ptokens pstores pentry oldlabels Q.
   have Accepted:=MemoryQueueExactCapacity.MemoryQueueExactCapacity.input_acceptance_by_label_count q choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)old i0 s0 i1 s1 v0 v1 n ptokens pstores pentry oldlabels Q Input.
   have Labels:=MemoryQueueExactCapacity.MemoryQueueExactCapacity.input_next_labels q choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)old i0 s0 i1 s1 v0 v1 n ptokens pstores pentry oldlabels(Some e)Q Input.
   exists n,old,i0,s0,ptokens,pstores,pentry,oldlabels,pcache,pquery,poutput,v0.
   split;first reflexivity. split;first exact Prior. split;first exact Bound. split;first exact Accepted.
   rewrite Entry. exact Labels.
Qed.
Print Assumptions backend_queue_transition.
End EXMemoryBackendQueueCapacity.
