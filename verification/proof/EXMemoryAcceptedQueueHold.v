From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryAcceptedNoEarlyReference MemoryQueueReferenceHold DUTMemoryReportCooldownPrefix.
Module EXMemoryAcceptedQueueHold.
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
Hypothesis E:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output.
Hypothesis Accepted:is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Theorem accepted_next_preserves_labels p1 i1 s1
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 states i1 s1)next_entry:
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state next))next_entry labels=
 if MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state next))then labels else[::].
Proof.
 have Unobserved:=EXMemoryAcceptedNoEarlyReference.EXMemoryAcceptedNoEarlyReference.accepted_next_reference_false q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support E Accepted q p1 i1 s1 next.
 have[e[id[issue Details]]]:=EXMemoryAcceptedOwnerTiming.EXMemoryAcceptedOwnerTiming.accepted_current_owner q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support E Accepted.
 destruct Details as[Entry[Token[Recorded[Slot[WB[State[Response[Query[Output Prev]]]]]]]]].
 destruct Prev as[n[oldest[sample0[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[before[Cycle[Previous Incomplete]]]]]]]]]]]]].
 have Quiet:=DUTMemoryReportCooldownPrefix.DUTMemoryReportCooldownPrefix.accepted_next_no_enqueue q q choices _ _ _ _ _ _ _ _ _ _ before view next Accepted.
 exact(MemoryQueueReferenceHold.MemoryQueueReferenceHold.quiet_unobserved_preserves view next q next_entry labels Unobserved Quiet).
Qed.
End Accepted.
Print Assumptions accepted_next_preserves_labels.
End EXMemoryAcceptedQueueHold.
