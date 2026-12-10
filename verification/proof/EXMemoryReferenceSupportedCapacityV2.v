From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryAcceptedReferenceDeadlineV2 MemoryQueueExecutionCapacity.
Module EXMemoryReferenceSupportedCapacityV2.
Section Accepted.
Context (q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (inputs:seq(VarOrder.T*seq bits))(initial:LoCircuit.LoCircuit.circuit_state)(k:nat)
 (older:LoCircuit.LoCircuit.circuit_state)(edge_inputs:seq(VarOrder.T*bits))(states:LoCircuit.LoCircuit.circuit_state)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)
 (tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(stores:nat->option Store.t)
 (entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)(labels:seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture))
 (cache query output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture).
Hypothesis Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Support:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial.
Context (items:seq MemoryQueueFiniteSchedule.MemoryQueueFiniteSchedule.event).
Hypothesis Safety:MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Hypothesis Events:MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output items.
Theorem supported_deadline:MemoryQueueEventCapacity.MemoryQueueEventCapacity.deadline items.
Proof.
 have Local:=EXMemoryAcceptedReferenceDeadlineV2.EXMemoryAcceptedReferenceDeadlineV2.successful_reference_local_deadline q choices inputs initial Initialize Along Support Safety.
 exact(MemoryQueueExecutionDeadline.MemoryQueueExecutionDeadline.history_deadline _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events Local).
Qed.
Theorem supported_bound:size labels<=1.
Proof. exact(MemoryQueueExecutionCapacity.MemoryQueueExecutionCapacity.history_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events supported_deadline). Qed.
Theorem supported_not_full:
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.actual_full q(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
Proof. exact(MemoryQueueExecutionCapacity.MemoryQueueExecutionCapacity.pending_not_full _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events supported_deadline). Qed.
Theorem supported_input_accepted:
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. exact(MemoryQueueExecutionCapacity.MemoryQueueExecutionCapacity.pending_input_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events supported_deadline). Qed.
Theorem supported_input_singleton:
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->labels=[::entry].
Proof. exact(MemoryQueueExecutionCapacity.MemoryQueueExecutionCapacity.pending_input_singleton _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Events supported_deadline). Qed.
End Accepted.
Print Assumptions supported_bound.
Print Assumptions supported_input_accepted.
Print Assumptions supported_input_singleton.
End EXMemoryReferenceSupportedCapacityV2.
