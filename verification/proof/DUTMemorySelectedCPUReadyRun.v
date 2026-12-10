From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemorySelectedCPUReady DUTMemorySavedCPUSelectorWidthRun.
Module DUTMemorySelectedCPUReadyRun.
Theorem reached_selected_cpu_request_ready choices initial_inputs initial whole id phase previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::false;false] ->
 is_zero(Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 92%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Initialize Reached Chosen Active.
 have Width:=DUTMemorySavedCPUSelectorWidthRun.DUTMemorySavedCPUSelectorWidthRun.reached_width choices initial_inputs initial whole id(ActualRegisterLane.ActualRegisterLane.lane_store view)Initialize Reached.
 exact(DUTMemorySelectedCPUReady.DUTMemorySelectedCPUReady.selected_cpu_request_ready view Width Chosen Active).
Qed.
Print Assumptions reached_selected_cpu_request_ready.
End DUTMemorySelectedCPUReadyRun.
