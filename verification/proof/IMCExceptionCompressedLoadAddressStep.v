From NutProof Require IMCExceptionMemoryOwner IMCExceptionReferenceMemoryVMOff IMCExceptionLoadVirtualAddressIndexedStep IMCExceptionCompressedMemoryVMOff IMCExceptionMemoryBranch.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFOperandIndexedReadBridge FrontendIMCLegalInstructionDomain.
From NutProof Require ReferenceMemoryOrdinaryLoadsAddress MemoryOrdinaryLoadAddressEventSupport MemoryCanonicalAddress39 ReferenceMemoryLD ReferenceRFIndexedRead RFSelectedRegisterReadAgreement DUTMemoryLoadRecordedFields ReferenceMemoryLoadLeftIndex MemoryAddressPointSource MemoryLoadAddressPointOldHead MemoryLoadAddressEnableWidthGate DUTMemoryReportAddressRoute DUTMemoryRequestAddress MemoryOrdinaryLoadInstruction ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord EXMemoryObservedOldHead MemoryDataPointOldHead MemoryDataPointDoubleStore MemoryStoreDataAssertionBridge ReferenceMemoryStoreDoubleActiveData MemoryStoreDataEnableWidthGate RFPhaseDirectSelectedRead ReferenceMemoryStoreSourceIndex DUTMemoryStoreRegisterSourceIssue.
From NutProof Require CompressedMemoryAddressFromRecordedPacket IMCMemoryActualSelection ReferenceCompressedMemoryReportAddress CompressedMemoryRequestReportAddress ReferenceCompressedMemoryVirtualAddress.
Module IMCExceptionCompressedLoadAddressStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Section Actual.
Context {choices cycle older i0 s0 i1 s1}
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)
 (before_tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)(before_stores:nat->option Store.t)(events:seq ledger_event).
Let k:=cycle.+1.
Let view:=after.
Let states:=s1.
Let previous:=s0.
Let edge_inputs:=i1.
Let tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)before_tokens.
Let stores:=EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)before_stores.
Theorem actual_address op inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 82)lo_module_0_ports lo_module_0_stmts lo_assert_82_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(CompressedMemoryRequestReportAddress.CompressedMemoryRequestReportAddress.virtual_address op(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9140%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9139%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Enabled StoreKind Pattern Canonical IH.
 have WidthEnabled:=MemoryLoadAddressEnableWidthGate.MemoryLoadAddressEnableWidthGate.address_enable_width_enable view Enabled.
 have [Legal [Startup [History Case]]]:=Scope.
 have Quiet:=IMCExceptionMemoryBranch.IMCExceptionMemoryBranch.read view Case WidthEnabled.
 have[owner[issue[captured[old[Link[Head[Token[Slot At]]]]]]]]:=IMCExceptionFinalOldHead.IMCExceptionFinalOldHead.read_enabled_old_head k view inputs initial tokens stores entry labels cache query output Initialize Along Legal Startup History Quiet Execution WidthEnabled.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view WidthEnabled.
 have Selected:is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { apply(IMCMemoryActualSelection.IMCMemoryActualSelection.compressed_selected view op);[by rewrite StoreKind|exact Pattern]. }
 have[FU Captured]:=MemoryAddressPointSource.MemoryAddressPointSource.same_link_old_address_source MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]owner issue Initialize Along Link Head Token At.
 have Address:=MemoryLoadAddressPointOldHead.MemoryLoadAddressPointOldHead.same_link_old_head_address choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]Link Head Evaluate Valid.
 have Actual:=CompressedMemoryAddressFromRecordedPacket.CompressedMemoryAddressFromRecordedPacket.actual_captured_address choices cycle older i0 s0 i1 s1 before_tokens before_stores events before after owner issue captured op Ledger Evaluate Slot Selected IH At FU Captured.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have VMoff:=IMCExceptionCompressedMemoryVMOff.IMCExceptionCompressedMemoryVMOff.reached_vm_off choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)op Initialize (proj1 Scope) Reached.
 have Report:=ReferenceCompressedMemoryReportAddress.ReferenceCompressedMemoryReportAddress.actual_report_address view op Selected VMoff.
 have Sum:=ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.actual_virtual_sum view op.
 change(Store.acc(ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.virtual_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=CompressedMemoryRequestReportAddress.CompressedMemoryRequestReportAddress.virtual_address op(ActualRegisterLane.ActualRegisterLane.lane_store view))in Sum.
 have CapturedVirtual:DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured=LoCircuit.LoCircuit.fit(Fuint 39)(CompressedMemoryRequestReportAddress.CompressedMemoryRequestReportAddress.virtual_address op(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { unfold CompressedMemoryRequestReportAddress.CompressedMemoryRequestReportAddress.virtual_address. rewrite DUTMemoryRequestAddress.DUTMemoryRequestAddress.fit39_over64. exact Actual. }
 have Width:=proj1 Canonical.
 rewrite /ReferenceCompressedMemoryReportAddress.ReferenceCompressedMemoryReportAddress.report_port StoreKind Sum(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width)in Report.
 rewrite Address /EXMemoryReportQueueLoadAddress.EXMemoryReportQueueLoadAddress.captured_address_value CapturedVirtual(MemoryCanonicalAddress39.MemoryCanonicalAddress39.format_roundtrip _ Canonical)Report. reflexivity.
Qed.
End Actual.
End IMCExceptionCompressedLoadAddressStep.
