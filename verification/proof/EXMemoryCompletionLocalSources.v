From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require MemoryWidthEnabledCaptureLocal EXMemoryReachedLSUControls EXMemoryCacheOwnerCompletion DUTLSUHealthyNoTrap DUTLSUReverseCompletionInner DUTLSUReverseCompletionSelect EXMemoryEnabledConsumptionExecution.
Module EXMemoryCompletionLocalSources.







Definition healthy_sources(store:Store.t):Prop:=
 is_zero(Store.acc 44971%num store)=true /\is_zero(Store.acc 44972%num store)=true /\
 is_zero(Store.acc 1055%num store)=true /\is_zero(Store.acc 1053%num store)=true.
Definition local_completion_cause store tokens entry:Prop:=healthy_sources store \/
 (EXMemoryCacheOwnerCompletion.EXMemoryCacheOwnerCompletion.live_owner tokens entry /\is_zero(Store.acc 1068%num store)=false).
Definition completion_phase(store:Store.t):Prop:=
 (Store.acc 45243%num store=from_nat 2 2 /\is_zero(Store.acc 1068%num store)=false) \/
 Store.acc 45243%num store=from_nat 2 3.
Definition point_store {choices}(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
(* No completion_no_trap_run premise. Actual four local fault sources, or a
   real same-history live-owner backend return, imply no trap internally. *)
Theorem completion_from_local_sources q choices inputs initial k previous edge_inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)
 tokens stores entry labels cache query output owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 is_zero(Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 local_completion_cause(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry ->
 Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\completion_phase(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Initialize Along E Slot FU Flush Consume Cause.
 have History:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Trap:Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { destruct Cause as[[Read[Write[LoadPF StorePF]]]|[Owner Backend]].
   - exact(DUTLSUHealthyNoTrap.DUTLSUHealthyNoTrap.same_owner_fault_flags_no_trap choices k states tokens stores previous edge_inputs view owner Origin Slot FU Read Write LoadPF StorePF).
   - exact(EXMemoryCacheOwnerCompletion.EXMemoryCacheOwnerCompletion.backend_live_owner_no_trap q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Owner Backend). }
 have Valid:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.actual_validity q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output _ _ _ view History.
 have FlushWord:=EXMemoryEnabledConsumptionExecution.EXMemoryEnabledConsumptionExecution.flush_zero_false view Flush.
 have Input:=DUTLSUInputLive.DUTLSUInputLive.same_slot_is_lsu_input _ _ _ _ _ view tokens owner Valid Slot FU FlushWord.
 have Active:is_zero(Store.acc 41573%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Input.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have[Idle Function]:=EXMemoryReachedLSUControls.EXMemoryReachedLSUControls.reached_active_controls choices inputs initial k _ Initialize Along Reached Active.
 have[Flow Window]:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have Width:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow.
 have NoTrap:is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Trap.
 have Complete:=DUTLSUReverseCompletionSelect.DUTLSUReverseCompletionSelect.selected_lsu_active view FU Consume.
 destruct Function as[b0[b1[b2[b3[b4[b6 Function]]]]]].
 have Phase:=DUTLSUReverseCompletionInner.DUTLSUReverseCompletionInner.selected_completion_phase view b0 b1 b2 b3 b4 b6 Width Idle Function Active NoTrap Complete.
 exact(conj Trap Phase).
Qed.
Theorem point_completion_from_local_sources q choices inputs initial(p:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices p)=Some owner ->Store.acc 7967%num(point_store p)=from_nat 3 1 ->
 is_zero(Store.acc 7951%num(point_store p))=true ->is_zero(Store.acc 8256%num(point_store p))=false ->
 local_completion_cause(point_store p)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices p)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices p) ->
 Store.acc 42680%num(point_store p)=[::false] /\completion_phase(point_store p).
Proof.
 destruct p as[k previous edge_inputs states view tokens stores entry labels cache query output].
 exact(completion_from_local_sources q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output owner).
Qed.
(* Only one capture and one actual completion edge are left as local causal
   obligations. No all-run decode-clear or all-run no-trap restriction. *)
Theorem enabled_local_completion_phase q choices inputs initial k previous edge_inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)
 tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable(MemoryWidthEnabledOwnerClassification.MemoryWidthEnabledOwnerClassification.assertion_index q))lo_module_0_ports lo_module_0_stmts(MemoryWidthEnabledOwnerClassification.MemoryWidthEnabledOwnerClassification.assertion_enable q)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 exists owner issue capture_cycle source consume,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner /\stores owner=Some issue /\
 NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)consume /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)2 consume(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output) /\
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)capture_cycle source /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices capture_cycle false source /\
 (MemoryProofSupportDomain.MemoryProofSupportDomain.decode_clear source ->
 local_completion_cause(point_store consume)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices consume)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices consume) ->
 Store.acc 42680%num(point_store consume)=[::false] /\completion_phase(point_store consume)).
Proof.
 move=>Initialize Along E Enabled.
 have[owner[issue[capture_cycle[source[consume[Checker[At[PE[Chain[EX[Consume[Reset[Flush[Reached[Capture[Ordinary[Word[FU Current]]]]]]]]]]]]]]]]]]:=NutProof.MemoryWidthEnabledCaptureLocal.MemoryWidthEnabledCaptureLocal.enabled_consumption_local_decode q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize E Enabled.
 destruct Current as[CurrentFU ClearFU].
 exists owner,issue,capture_cycle,source,consume.
 split;first exact Checker. split;first exact At. split;first exact PE. split;first exact Chain.
 split;first exact Reached. split;first exact Capture. move=>Clear Cause.
 exact(point_completion_from_local_sources q choices inputs initial consume owner Initialize Along PE EX(ClearFU Clear)Flush Consume Cause).
Qed.
Print Assumptions completion_from_local_sources.
Print Assumptions enabled_local_completion_phase.
End EXMemoryCompletionLocalSources.
