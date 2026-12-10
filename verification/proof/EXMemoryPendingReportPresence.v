From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingReportFlags DUTMemoryReportPresence.
Module EXMemoryPendingReportPresence.
Section Actual.
Context {choices k older edge_inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states).
Theorem pending_input_present q inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid(DUTMemoryReportPresence.DUTMemoryReportPresence.selected_queue(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Initialize Along E Mode Backend.
 have Flags:=EXMemoryPendingReportFlags.EXMemoryPendingReportFlags.same_execution_pending_flags q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along E(or_intror Mode).
 destruct E as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |n old i0 s0 i1 s1 ptokens pstores pentry plabels pcache pquery poutput v0 v1 PE Prefix H].
 - have[_[Idle Rest]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control _ _ _ _ _ _ view First.
   rewrite Idle in Mode. discriminate Mode.
 - exact(DUTMemoryReportPresence.DUTMemoryReportPresence.report_input_present v0 v1 Backend Flags).
Qed.
Theorem pending_input_full_gate q inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists e d f,
 let queue:=DUTMemoryReportPresence.DUTMemoryReportPresence.selected_queue(ActualRegisterLane.ActualRegisterLane.lane_store view) in
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg queue)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::e] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg queue)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::d] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg queue)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::f] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire queue)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::negb(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f)].
Proof.
 move=> Initialize Along E Mode Backend.
 have Flags:=EXMemoryPendingReportFlags.EXMemoryPendingReportFlags.same_execution_pending_flags q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along E(or_intror Mode).
 destruct E as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |n old i0 s0 i1 s1 ptokens pstores pentry plabels pcache pquery poutput v0 v1 PE Prefix H].
 - have[_[Idle Rest]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control _ _ _ _ _ _ view First.
   rewrite Idle in Mode. discriminate Mode.
 - exact(DUTMemoryReportPresence.DUTMemoryReportPresence.present_input_full_gate v0 v1 Backend Flags).
Qed.
End Actual.
Print Assumptions pending_input_present.
Print Assumptions pending_input_full_gate.
End EXMemoryPendingReportPresence.
