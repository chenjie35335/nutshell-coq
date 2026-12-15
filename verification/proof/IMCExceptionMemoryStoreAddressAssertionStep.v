From NutProof Require IMCExceptionMemoryOwner IMCExceptionStoreAddressEventStep.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCMemoryConcreteEventSupport MemoryActualTraceLedger MemoryStoreAddressAssertionBridge.
From NutProof Require RFOperandIndexedReadBridge.
(* Local query IH only: never a supported_run environment restriction. *)
Module IMCExceptionMemoryStoreAddressAssertionStep.
Theorem actual_joint_step choices inputs initial before after:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true= Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after) (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::]
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false= Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))[::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->
 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_address_event(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
Proof.
 move=>Init Along Domain Prior Link Evaluate Payload.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual PrefixRun NextTrace].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Evaluate,Payload,Prior|-*.
 have OldTrace:= EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 s0 v0 tokens stores entry labels cache query output Actual.
 have[events Ledger]:= MemoryActualTraceLedger.MemoryActualTraceLedger.from_trace MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k s0 tokens stores entry labels cache query output OldTrace.
 have Next:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_next MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual PrefixRun NextTrace.
 apply(MemoryStoreAddressAssertionBridge.MemoryStoreAddressAssertionBridge.write_from_address_equality v1). move=>Enabled.
 exact(IMCExceptionStoreAddressEventStep.IMCExceptionStoreAddressEventStep.actual_address v0 v1 tokens stores events inputs initial _ _ _ _ _ Ledger Init Along Domain Next Evaluate Enabled(Payload Enabled)Prior).
Qed.
End IMCExceptionMemoryStoreAddressAssertionStep.
