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
Module EXMemoryCPUCacheFaultGlobal.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem execution_cpu_cache_clear q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 forall captured,cache=Some captured ->
 LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store captured))=from_nat 2 0 ->
 Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Initialize Along E.
 destruct E as[initial_inputs first_inputs first_states first_view First Prefix FirstHistory|n older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Prior Prefix NextHistory];move=>captured Recorded Chosen.
 - discriminate Recorded.
 - have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Prior.
   have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n older i0 s0 v0 tokens stores entry labels cache query output Prior.
   have QueryNone:query=None.
   { have[Earlier|[Idle[Busy New]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance_cases n(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache captured Recorded.
     - have CPU:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache by exists captured;exact(conj Earlier Chosen).
       have[Mode[Empty Rest]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow)CPU. exact Empty.
     - subst captured.
       change(LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=from_nat 2 0)in Chosen.
       change(is_zero(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true)in Idle.
       have[Width Reset]:=EXMemoryCacheRetainedOwnerStepExplicit.EXMemoryCacheRetainedOwnerStepExplicit.busy_next_reset_clear q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n s0 tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle n)older i0 v0 History Busy.
       have IdleWord:Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false;false;false].
       { have Zero:=@is_zero_zeros _ Idle. rewrite Width in Zero. exact Zero. }
       have Launch:=DUTMemoryCacheControl.DUTMemoryCacheControl.idle_launch_active v0 IdleWord Busy.
       have Fire:=DUTMemoryCacheControl.DUTMemoryCacheControl.launch_implies_request_fire v0 Launch.
       have CPU:=DUTMemoryCPURequestRoute.DUTMemoryCPURequestRoute.selected_cpu_request v0 Chosen Fire.
       destruct output as[pending|]eqn:Output.
       + have Separate:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.credits_separate _ _ _ _ _ _ Flow.
         destruct Separate as[Empty|Impossible];first exact Empty. discriminate Impossible.
       + have[Empty Physical]:=EXMemoryDirectLaunchFaultStep.EXMemoryDirectLaunchFaultStep.direct_launch_query_empty q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query None Initialize Along Prior(erefl _)CPU. exact Empty. }
   have[Load Store]:=EXMemoryQueryEmptyFaultGlobal.EXMemoryQueryEmptyFaultGlobal.execution_query_none_next_clear q choices inputs initial n older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Prior QueryNone.
   have LoadCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault.
   have StoreCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault.
   split;[by rewrite LoadCarry|by rewrite StoreCarry].
Qed.
Theorem execution_backend_fault_clear q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Initialize Along E Backend.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output History.
 have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache q choices k states tokens stores entry labels cache query output Pipeline.
 have[captured[At[Witness[Fire Chosen]]]]:=EXMemoryBackendRequestClient.EXMemoryBackendRequestClient.backend_has_same_request_client q choices k states tokens stores entry labels cache(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view CacheHistory Backend.
 have[Load Store]:=execution_cpu_cache_clear q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E captured At Chosen.
 have PortLoad:Store.acc 3643%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 view)Load.
 have PortStore:Store.acc 3642%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 view)Store.
 split;first exact(DUTLSUPFRoute.DUTLSUPFRoute.clear_route view PortLoad PortStore).
 exact(conj PortLoad PortStore).
Qed.
Print Assumptions execution_cpu_cache_clear.
Print Assumptions execution_backend_fault_clear.
End EXMemoryCPUCacheFaultGlobal.
