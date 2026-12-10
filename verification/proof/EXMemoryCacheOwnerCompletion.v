From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution DUTMemoryRequestPipelineSuccessfulNoFault DUTMemoryRequestPipelineControl DUTLSUPFRoute EXMemorySuccessfulOutputFaultClear.
From NutProof Require EXMemoryRetainedOwnerStable EXMemoryRetainedOrigin PipelineEmptyWBTokenNoFlush DUTLSUHealthyNoTrap.
From NutProof Require EXMemoryProductiveOutputSeed EXMemoryPendingCompletedControlStep DUTLSUFullResponseComplete.
From NutProof Require EXMemoryCPUCacheFaultGlobal EXMemoryBackendRequestClient.
Module EXMemoryCacheOwnerCompletion.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
(* Logical live-owner branch of the joint induction. No walker phase, cache-accept
   token equality, PF value, or environmental support condition is part of it. *)
Definition live_owner tokens entry:Prop :=exists e id,
 entry=Some e /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\ EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None.
Theorem backend_live_owner_no_trap q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 live_owner tokens entry ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Initialize Along E Owner Backend.
 destruct Owner as[e[id[Entry[CapturedE[Slot WB]]]]].
 have[PF Ports]:=EXMemoryCPUCacheFaultGlobal.EXMemoryCPUCacheFaultGlobal.execution_backend_fault_clear q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Backend.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have[Flush RestFlush]:=PipelineEmptyWBTokenNoFlush.PipelineEmptyWBTokenNoFlush.no_wb_token_no_flush view tokens Valid WB.
 have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have[FU[Input[Read[Write RestAlignment]]]]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment q choices inputs initial k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view e id Initialize Along History Witness Reached CapturedE Slot Flush.
 exact(DUTLSUHealthyNoTrap.DUTLSUHealthyNoTrap.same_owner_no_trap choices k states tokens stores previous edge_inputs view id Origin Slot FU Write Read PF).
Qed.
Theorem full_backend_live_owner q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 live_owner tokens entry ->
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists e id,entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\
 Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Some id else None).
Proof.
 move=>Initialize Along E Owner Full Response.
 have NoTrap:=backend_live_owner_no_trap q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Owner Response.
 destruct Owner as[e[id[Entry[Token[Slot WB]]]]].
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output History.
 have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache q choices k states tokens stores entry labels cache query output Pipeline.
 have[c[At[Witness[Fire Chosen]]]]:=EXMemoryBackendRequestClient.EXMemoryBackendRequestClient.backend_has_same_request_client q choices k states tokens stores entry labels cache(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view CacheHistory Response.
 have CPU:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache by exists c;exact(conj At Chosen).
 have[Mode Rest]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow)CPU.
 have Prefix:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)states.
 { destruct E;assumption. }
 destruct Prefix as[sample[samples[future[Whole Run]]]].
 have InnerResponse:is_zero(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view). exact Response. }
 have Inner:=DUTLSUFullResponseComplete.DUTLSUFullResponseComplete.full_response_completes view Mode Full InnerResponse.
 have[Consume NextWB]:=EXMemoryPendingCompletedControlStep.EXMemoryPendingCompletedControlStep.owned_completed_response q choices inputs initial sample samples future k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view e id Whole Initialize Along Run History Entry Token Slot WB Inner.
 exists e,id. exact(conj Entry(conj Token(conj NoTrap(conj Consume NextWB)))).
Qed.
Print Assumptions backend_live_owner_no_trap.
Print Assumptions full_backend_live_owner.
End EXMemoryCacheOwnerCompletion.
