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
Module EXMemoryBackendReportReceipt.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Definition queue_of_write(write:bool):MemoryQueueControlEdge.MemoryQueueControlEdge.queue :=
 if write then MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue else MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue.
Lemma flags_direction(r w write:bool):
 (r=true \/w=true) ->(r=true ->write=false) ->(w=true ->write=true) ->r=negb write /\w=write.
Proof. destruct r,w,write;intuition discriminate. Qed.
Theorem backend_report_same_retained_instruction q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists credit e id issue,
 cache=Some credit /\entry=Some e /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\stores id=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit e /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid(queue_of_write(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)))(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Initialize Along E Backend.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output History.
 have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache q choices k states tokens stores entry labels cache query output Pipeline.
 have[credit[Cache[Witness[Fire Chosen]]]]:=EXMemoryBackendRequestClient.EXMemoryBackendRequestClient.backend_has_same_request_client q choices k states tokens stores entry labels cache(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view CacheHistory Backend.
 have Retained:=EXMemoryCacheRetainedOwnerExplicit.EXMemoryCacheRetainedOwnerExplicit.cache_cpu_has_retained_owner q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have[e[id[issue[Entry[Token[Recorded[IssueAge[CreditAge[CaptureAge Origin]]]]]]]]]:=Retained credit Cache Chosen.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have CPU:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
 { exists credit. exact(conj Cache Chosen). }
 have[Mode Rest]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow)CPU.
 have Live:=EXMemoryPendingReportFlags.EXMemoryPendingReportFlags.same_execution_pending_flags q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E(or_intror Mode).
 have QueueHistory:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue q choices k states tokens stores entry labels cache CacheHistory.
 have Joint:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.projects_same_joint q choices k states tokens stores entry labels QueueHistory.
 have[state[Root[[r[w[Read Write]]] Owned]]]:=EXMemoryReportJointFlags.EXMemoryReportJointFlags.current_flags_owned choices k states tokens stores entry Joint.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have[kstate[KRoot Kinds]]:=EXMemoryReportJointKinds.EXMemoryReportJointKinds.current_flag_kinds choices k states tokens stores entry Joint.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in KRoot. injection KRoot as Same. subst kstate.
 rewrite Entry in Kinds.
 change((is_zero(Store.acc 13%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=false) /\(is_zero(Store.acc 11%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=true))in Kinds.
 have LiveBits:r=true \/w=true.
 { unfold DUTMemoryReportFlagLiveStep.DUTMemoryReportFlagLiveStep.live in Live. rewrite Read Write in Live.
   destruct r,w.
   - left;reflexivity.
   - left;reflexivity.
   - right;reflexivity.
   - destruct Live as[Bad|Bad];discriminate Bad. }
 have RKind:r=true ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=false.
 { move=>R. apply(proj1 Kinds). rewrite Read R;reflexivity. }
 have WKind:w=true ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e=true.
 { move=>W. apply(proj2 Kinds). rewrite Write W;reflexivity. }
 have[KindR KindW]:=flags_direction r w(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)LiveBits RKind WKind.
 have[Tr[Tw[Er[Ew[ReportR ReportW]]]]]:=DUTMemoryReportFlags.DUTMemoryReportFlags.flag_and_report_nodes choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states view r w Read Write.
 cbn zeta in ReportR,ReportW.
 have Response:is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.report_fire_is_inner_response view)(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view). exact Backend. }
 have ReportRead:Store.acc 1798%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::negb(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)].
 { rewrite ReportR Response KindR. reflexivity. }
 have ReportWrite:Store.acc 1790%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e].
 { rewrite ReportW Response KindR KindW. destruct(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e);reflexivity. }
 have[InputRead InputWrite]:=DUTMemoryReportQueueView.DUTMemoryReportQueueView.actual_report_to_queue choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states view(negb(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)ReportRead ReportWrite.
 have Input:Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid(queue_of_write(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e)))(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { case Kind:(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write e).
   - rewrite Kind in InputWrite. exact InputWrite.
   - rewrite Kind in InputRead. exact InputRead. }
 have[PF Ports]:=EXMemoryCPUCacheFaultGlobal.EXMemoryCPUCacheFaultGlobal.execution_backend_fault_clear q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Backend.
 exists credit,e,id,issue. exact(conj Cache(conj Entry(conj Token(conj Recorded(conj Origin(conj Input PF)))))).
Qed.
Print Assumptions backend_report_same_retained_instruction.
End EXMemoryBackendReportReceipt.
