From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionStoreDataIndexedStep MemoryActualTraceLedger IMNoExceptionMemoryObservationBoundary.
From NutProof Require IMNoExceptionMemoryDecodedIM IMReferenceMemoryOrdinarySelection MemoryStoreDataAssertionBridge MemoryStoreDataEnableWidthGate.
From NutProof Require RFOperandIndexedReadBridge.
(* Local query IH only: never a supported_run environment restriction. *)
Module IMNoExceptionStoreDataIndexedAssertionStep.















Theorem actual_joint_step choices inputs initial before after:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true= Some initial ->
 lo_assumptions_along choices inputs ->IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))[::](LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))))(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::]
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false= Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))[::](LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->
 IMNoExceptionMemoryObservationBoundary.IMNoExceptionMemoryObservationBoundary.payload_compatible(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
Proof.
 move=>Init Along Domain Sources Link Evaluate Payload.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual PrefixRun NextTrace].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in Evaluate,Payload,Sources|-*.
 have OldTrace:= EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 s0 v0 tokens stores entry labels cache query output Actual.
 have[events Ledger]:= MemoryActualTraceLedger.MemoryActualTraceLedger.from_trace MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k s0 tokens stores entry labels cache query output OldTrace.
 have Reached:= EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k s0 tokens stores entry labels cache query output OldTrace(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
 apply(MemoryStoreDataAssertionBridge.MemoryStoreDataAssertionBridge.write_from_data_equality v1). move=>Enabled.
 have Related:=Sources Enabled.
 have Width:= MemoryStoreDataEnableWidthGate.MemoryStoreDataEnableWidthGate.data_enable_width_enable v1 Enabled.
 have MemoryValid:= MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid v1 Width.
 have[RefValid Rest]:= ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked v1(or_introl MemoryValid).
 have ReachedAfter:= EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k.+1 s1 _ _ _ _ _ _ _ NextTrace(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
 have DecodedIM:= IMNoExceptionMemoryDecodedIM.IMNoExceptionMemoryDecodedIM.reached_decoded choices inputs initial k.+1 s0 i1 s1 v1 Init Domain ReachedAfter RefValid.
 have Ordinary:= IMReferenceMemoryOrdinarySelection.IMReferenceMemoryOrdinarySelection.write_ordinary v1 DecodedIM MemoryValid.
 have Restriction:= Payload Enabled.
 have Next:= EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_next MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual PrefixRun NextTrace.
 destruct Ordinary as[n[Bound Pattern]].
 have Event:= conj Bound(conj Pattern(@IMNoExceptionMemoryObservationBoundary.IMNoExceptionMemoryObservationBoundary.payload_at_size(ActualRegisterLane.ActualRegisterLane.lane_store v1)n Bound Pattern Restriction)).
 exact(IMNoExceptionStoreDataIndexedStep.IMNoExceptionStoreDataIndexedStep.compatible_store_data v0 v1 tokens stores events inputs initial _ _ _ _ _ Ledger Init Along Domain Next Evaluate Enabled (ex_intro _ n Event) Related).
Qed.
End IMNoExceptionStoreDataIndexedAssertionStep.
Print Assumptions IMNoExceptionStoreDataIndexedAssertionStep.actual_joint_step.
