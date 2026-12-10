From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestor MemoryStoreAddressLabelledOldHead EXMemoryTraceQueueLegal.
Module MemoryStoreAddressPointOldHead.
Definition point_store {choices}(p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Store.t:=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Theorem same_link_old_head_address choices inputs initial (old current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured tail:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)old current ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=Some captured::tail ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current) ->
 is_zero(Store.acc(8774%num)(point_store current))=false ->
 Store.acc 9128%num(point_store current)=EXMemoryReportQueueStoreAddress.EXMemoryReportQueueStoreAddress.captured_address_value captured.
Proof.
 move=> Link Head Evaluate Valid.
 destruct Link as[k previous0 i0 s0 i1 s1 tokens stores entry labels cache query output before after Execution Prefix TraceNext].
 cbn [EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual point_store] in Head, Evaluate, Valid |- *.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous0 i0 s0 before tokens stores entry labels cache query output Execution.
 have Queue:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_queue_history _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 exact(MemoryStoreAddressLabelledOldHead.MemoryStoreAddressLabelledOldHead.old_head_address choices k previous0 i0 s0 i1 s1 tokens stores entry labels captured tail before after Queue Evaluate Head Valid).
Qed.
Print Assumptions same_link_old_head_address.
End MemoryStoreAddressPointOldHead.
