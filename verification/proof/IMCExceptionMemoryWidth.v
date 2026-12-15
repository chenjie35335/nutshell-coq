From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionMemoryOwner IMCExceptionMemoryBranch IMCExceptionFinalOldHead.
From NutProof Require MemoryWidthPointOldHead MemoryWidthAssertionBridge.
Module IMCExceptionMemoryWidth.
Section Actual.
Context {choices states previous edge_inputs}(k:nat)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states).
Theorem write_width inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 Store.acc 9120%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Initialize Along Domain Execution Evaluate Enabled.
 have [Legal [Startup [History Case]]]:=Domain.
 have Quiet:=IMCExceptionMemoryBranch.IMCExceptionMemoryBranch.write view Case Enabled.
 have[owner[issue[captured[old[Link[Head[Token[Slot At]]]]]]]]:=IMCExceptionFinalOldHead.IMCExceptionFinalOldHead.write_enabled_old_head k view inputs initial tokens stores entry labels cache query output Initialize Along Legal Startup History Quiet Execution Enabled.
 have Same:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output))=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured.
 { change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured). by rewrite Slot Token. }
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view Enabled.
 have Width:=MemoryWidthPointOldHead.MemoryWidthPointOldHead.same_link_old_head_width MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]Initialize Along Link Head Same Evaluate Valid.
 exact Width.
Qed.
Theorem write_assert inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 lo_assert_backend_wbu_checker_assert_19_78 choices(LoFormalExpr.LoFormalExpr.Cycle k)states.
Proof.
 move=> Initialize Along Domain Execution Evaluate.
 apply(MemoryWidthAssertionBridge.MemoryWidthAssertionBridge.write_from_width_equality view).
 move=> Enabled. exact(write_width inputs initial tokens stores entry labels cache query output Initialize Along Domain Execution Evaluate Enabled).
Qed.
Theorem read_width inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 Store.acc 9136%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Initialize Along Domain Execution Evaluate Enabled.
 have [Legal [Startup [History Case]]]:=Domain.
 have Quiet:=IMCExceptionMemoryBranch.IMCExceptionMemoryBranch.read view Case Enabled.
 have[owner[issue[captured[old[Link[Head[Token[Slot At]]]]]]]]:=IMCExceptionFinalOldHead.IMCExceptionFinalOldHead.read_enabled_old_head k view inputs initial tokens stores entry labels cache query output Initialize Along Legal Startup History Quiet Execution Enabled.
 have Same:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output))=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured.
 { change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured). by rewrite Slot Token. }
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view Enabled.
 have Width:=MemoryWidthPointOldHead.MemoryWidthPointOldHead.same_link_old_head_width MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]Initialize Along Link Head Same Evaluate Valid.
 exact Width.
Qed.
Theorem read_assert inputs initial tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 lo_assert_backend_wbu_checker_assert_16_81 choices(LoFormalExpr.LoFormalExpr.Cycle k)states.
Proof.
 move=> Initialize Along Domain Execution Evaluate.
 apply(MemoryWidthAssertionBridge.MemoryWidthAssertionBridge.read_from_width_equality view).
 move=> Enabled. exact(read_width inputs initial tokens stores entry labels cache query output Initialize Along Domain Execution Evaluate Enabled).
Qed.
End Actual.
End IMCExceptionMemoryWidth.
