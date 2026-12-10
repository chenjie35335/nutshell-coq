From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestorHead MemoryWidthPointOldHead MemoryWidthAssertionBridge.
Module MemoryWidthSupportedEndpointsV2.
(* Conditional proof-side endpoints only. The original generated assertions and
   assumptions remain unchanged. Queue/head/width equalities are derived. *)
Section Actual.
Context {choices states previous edge_inputs}(k:nat)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states).
Theorem supported_write_width inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 Store.acc 9120%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Safety Execution Evaluate Enabled.
 have[owner[issue[captured[old[Link[Head[Token[Slot At]]]]]]]]:=EXMemoryReportExecutionAncestorHead.EXMemoryReportExecutionAncestorHead.write_enabled_old_head k view inputs initial tokens stores entry labels cache query output Initialize Along Decode CompleteSupport PendingSupport Safety Execution Enabled.
 have Same:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output))=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured.
 { change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured). by rewrite Slot Token. }
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view Enabled.
 have Width:=MemoryWidthPointOldHead.MemoryWidthPointOldHead.same_link_old_head_width MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]Initialize Along Link Head Same Evaluate Valid.
 exact Width.
Qed.
Theorem supported_write_assert inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 lo_assert_backend_wbu_checker_assert_19_78 choices(LoFormalExpr.LoFormalExpr.Cycle k)states.
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Safety Execution Evaluate.
 apply(MemoryWidthAssertionBridge.MemoryWidthAssertionBridge.write_from_width_equality view).
 move=> Enabled. exact(supported_write_width inputs initial tokens stores entry labels cache query output Initialize Along Decode CompleteSupport PendingSupport Safety Execution Evaluate Enabled).
Qed.
Theorem supported_read_width inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 Store.acc 9136%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Safety Execution Evaluate Enabled.
 have[owner[issue[captured[old[Link[Head[Token[Slot At]]]]]]]]:=EXMemoryReportExecutionAncestorHead.EXMemoryReportExecutionAncestorHead.read_enabled_old_head k view inputs initial tokens stores entry labels cache query output Initialize Along Decode CompleteSupport PendingSupport Safety Execution Enabled.
 have Same:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output))=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured.
 { change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured). by rewrite Slot Token. }
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view Enabled.
 have Width:=MemoryWidthPointOldHead.MemoryWidthPointOldHead.same_link_old_head_width MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]Initialize Along Link Head Same Evaluate Valid.
 exact Width.
Qed.
Theorem supported_read_assert inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.uninterrupted_memory_captures choices inputs initial ->
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 lo_assert_backend_wbu_checker_assert_16_81 choices(LoFormalExpr.LoFormalExpr.Cycle k)states.
Proof.
 move=> Initialize Along Decode CompleteSupport PendingSupport Safety Execution Evaluate.
 apply(MemoryWidthAssertionBridge.MemoryWidthAssertionBridge.read_from_width_equality view).
 move=> Enabled. exact(supported_read_width inputs initial tokens stores entry labels cache query output Initialize Along Decode CompleteSupport PendingSupport Safety Execution Evaluate Enabled).
Qed.
End Actual.
Print Assumptions supported_write_assert.
Print Assumptions supported_read_assert.
End MemoryWidthSupportedEndpointsV2.
