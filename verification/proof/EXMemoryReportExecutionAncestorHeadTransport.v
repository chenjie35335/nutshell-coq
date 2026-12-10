From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReferenceSupportedCapacityV2 EXMemoryAcceptedQueueHold EXMemoryReportExecutionAncestorFacts DUTMemoryReportCooldownPrefix EXMemoryAcceptedNoEarlyReference MemoryQueueReferenceHold.
Module EXMemoryReportExecutionAncestorHeadTransport.
Definition point_store {choices}(p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Store.t:=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Definition point_normal {choices}q(p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):bool:=MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p))).
Section Supported.
Context(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(inputs:seq(VarOrder.T*seq bits))(initial:LoCircuit.LoCircuit.circuit_state).
Hypothesis Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Support:MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial.
Hypothesis Safety:MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs).
Theorem report_singleton p captured:
 EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices p=Some captured ->Store.acc 45243%num(point_store p)=from_nat 2 2 ->point_normal q p=true ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(point_store p)=[::true] ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices p=[::Some captured] /\ is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(point_store p))=false.
Proof.
 destruct p as[k older i0 s0 v0 tok origin ent queued credit pending buffered].
 cbn[point_store point_normal EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution]. move=> E Entry Mode Normal Input.
 have[items Events]:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.execution_has_events _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Singleton:=EXMemoryReferenceSupportedCapacityV2.EXMemoryReferenceSupportedCapacityV2.supported_input_singleton q choices inputs initial k older i0 s0 v0 tok origin ent queued credit pending buffered Initialize Along Support items Safety Events Mode Normal Input.
 have Accepted:=EXMemoryReferenceSupportedCapacityV2.EXMemoryReferenceSupportedCapacityV2.supported_input_accepted q choices inputs initial k older i0 s0 v0 tok origin ent queued credit pending buffered Initialize Along Support items Safety Events Mode Input.
 change(ent=Some captured)in Entry. rewrite Entry in Singleton. exact(conj Singleton Accepted).
Qed.
Theorem accepted_link_hold p next:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p next ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(point_store p))=false ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices next=if point_normal q next then EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices p else[::].
Proof.
 move=> Link. destruct Link as[k older i0 s0 i1 s1 tok origin ent queued credit pending buffered v0 v1 E Prefix History].
 cbn[point_store point_normal EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]. move=> Accepted.
 exact(EXMemoryAcceptedQueueHold.EXMemoryAcceptedQueueHold.accepted_next_preserves_labels q choices inputs initial k older i0 s0 v0 tok origin ent queued credit pending buffered Initialize Along Support E Accepted(LoFormalExpr.LoFormalExpr.Cycle k.+1)i1 s1 v1(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tok ent)).
Qed.
Theorem accepted_link_cache_idle p next:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p next ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(point_store p))=false ->
 Store.acc 3436%num(point_store next)=[::false;false;false].
Proof.
 move=> Link. destruct Link as[k older i0 s0 i1 s1 tok origin ent queued credit pending buffered v0 v1 E Prefix History].
 cbn[point_store EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]. move=> Accepted.
 have[e[id[issue Details]]]:=EXMemoryAcceptedOwnerTiming.EXMemoryAcceptedOwnerTiming.accepted_current_owner q choices inputs initial k older i0 s0 v0 tok origin ent queued credit pending buffered Initialize Along Support E Accepted.
 destruct Details as[Entry[Token[Recorded[Slot[WB[State[Response[Query[Output Prev]]]]]]]]].
 destruct Prev as[n[oldest[sample0[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[before[Cycle[Previous Incomplete]]]]]]]]]]]]].
 have[Idle Quiet]:=DUTMemoryReportCooldownPrefix.DUTMemoryReportCooldownPrefix.backend_next_idle choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)oldest sample0 older i0 s0 i1 s1 before v0 v1 Response.
 exact Idle.
Qed.
Theorem partial_link_wb_empty p next:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p next ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(point_store p))=false ->Store.acc 45304%num(point_store p)=[::true] ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)=None.
Proof.
 move=> Link. destruct Link as[k older i0 s0 i1 s1 tok origin ent queued credit pending buffered v0 v1 E Prefix History].
 cbn[point_store EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]. move=> Accepted Partial.
 exact(EXMemoryAcceptedNoEarlyReference.EXMemoryAcceptedNoEarlyReference.accepted_partial_next_wb_none q choices inputs initial k older i0 s0 v0 tok origin ent queued credit pending buffered Initialize Along Support E Accepted Partial).
Qed.
End Supported.
Theorem quiet_link_hold q choices initial whole p next:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(point_store next)=false ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices next)))=false ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices next=if point_normal q next then EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices p else[::].
Proof.
 move=> Link. destruct Link as[k older i0 s0 i1 s1 tok origin ent queued credit pending buffered v0 v1 E Prefix History].
 cbn[point_store point_normal EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]. move=> Unobserved Quiet.
 exact(MemoryQueueReferenceHold.MemoryQueueReferenceHold.quiet_unobserved_preserves v0 v1 q _ queued Unobserved Quiet).
Qed.
Theorem wb_empty_link_reference_false q choices initial whole p next:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices p)=None ->
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(point_store next)=false.
Proof.
 move=> Link. destruct Link as[k older i0 s0 i1 s1 tok origin ent queued credit pending buffered v0 v1 E Prefix History].
 cbn[point_store EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]. move=> Empty.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Valid:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.actual_validity q choices initial whole k s0 tok origin ent queued credit pending buffered _ _ _ v0 Trace.
 exact(EXMemoryAcceptedNoEarlyReference.EXMemoryAcceptedNoEarlyReference.wb_none_next_reference_false choices _ _ _ _ _ _ _ v0 v1 k tok q Valid Empty).
Qed.
Theorem idle_link_quiet q choices initial whole p next:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole p next ->Store.acc 3436%num(point_store p)=[::false;false;false] ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices next)))=false.
Proof.
 move=> Link. destruct Link as[k older i0 s0 i1 s1 tok origin ent queued credit pending buffered v0 v1 E Prefix History].
 cbn[point_store EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]. move=> Idle.
 have Early:=DUTMemoryCacheCooldown.DUTMemoryCacheCooldown.idle_step_small v0 Idle.
 have Carry:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.current_carry choices _ _ _ _ _ _ _ v0 v1 DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.CacheState.
 cbn[DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.reg]in Carry.
 have Small:List.In(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))[::from_nat 3 0;from_nat 3 1;from_nat 3 2;from_nat 3 3;from_nat 3 4].
 { rewrite Carry. cbn in Early|-*. tauto. }
 have CacheZero:=DUTMemoryCacheCooldown.DUTMemoryCacheCooldown.small_disables_response v1 Small.
 have BackendZero:=DUTMemoryBackendCooldown.DUTMemoryBackendCooldown.cache_response_zero v1 CacheZero.
 rewrite -(DUTMemoryReportCooldown.DUTMemoryReportCooldown.response_same_backend v1)in BackendZero.
 exact(DUTMemoryReportCooldownPrefix.DUTMemoryReportCooldownPrefix.zero_no_enqueue q v1(DUTMemoryReportCooldown.DUTMemoryReportCooldown.response_zero_no_enqueue q choices _ _ _ _ _ _ _ v0 v1 BackendZero)).
Qed.
Print Assumptions report_singleton.
Print Assumptions partial_link_wb_empty.
End EXMemoryReportExecutionAncestorHeadTransport.
