From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReachedLSUControls MemoryCompletionSupportLayer EXMemoryPendingFlowExecution.
Module EXMemoryCompletionSupportedControls.
Theorem same_execution_controls q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output /\
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] /\
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 exists b0 b1 b2 b3 b4 b6,Store.acc 41569%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b0;b1;b2;b3;b4;false;b6].
Proof.
 move=> Initialize Along Domain Execution Input Consume Reset.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Execution.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Active:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Input.
 have[Idle Function]:=EXMemoryReachedLSUControls.EXMemoryReachedLSUControls.reached_active_controls choices inputs initial k _ Initialize Along Reached Active.
 have Trap:=MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_current q choices inputs initial k states tokens stores entry labels cache query output _ _ _ view Domain History(conj Active(conj Consume Reset)).
 exact(conj Flow(conj Idle(conj Trap Function))).
Qed.
Print Assumptions same_execution_controls.
End EXMemoryCompletionSupportedControls.
