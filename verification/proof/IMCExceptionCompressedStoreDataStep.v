From NutProof Require IMCExceptionMemoryOwner IMCExceptionFinalOldHead IMCExceptionMemoryBranch.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemoryStoreOperandFromPacket CompressedMemoryDataPointFormatStore CompressedMemoryRequestPayload RFOperandIndexedSelectedRead RFOperandIndexedReadBridge FrontendIMCLegalInstructionDomain.
From NutProof Require MemoryZeroStoreInstruction ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord EXMemoryObservedOldHead MemoryDataPointOldHead MemoryDataPointFormatStore MemoryStoreNarrowFormat MemoryStoreDataAssertionBridge ReferenceMemoryNarrowZeroWrite MemoryStoreDataEnableWidthGate RFPhaseDirectSelectedRead ReferenceMemoryStoreSourceIndex DUTMemoryStoreRegisterSourceIssue.
Module IMCExceptionCompressedStoreDataStep.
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
Theorem actual_data op inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 CompressedMemoryRequestPayload.CompressedMemoryRequestPayload.compatible op(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9124%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Enabled StoreKind Selected Compatible IH.
 have WidthEnabled:=MemoryStoreDataEnableWidthGate.MemoryStoreDataEnableWidthGate.data_enable_width_enable view Enabled.
 have [Legal [Startup [History Case]]]:=Scope.
 have Quiet:=IMCExceptionMemoryBranch.IMCExceptionMemoryBranch.write view Case WidthEnabled.
 have[owner[issue[captured[old[Link[Head[Token[Slot At]]]]]]]]:=IMCExceptionFinalOldHead.IMCExceptionFinalOldHead.write_enabled_old_head k view inputs initial tokens stores entry labels cache query output Initialize Along Legal Startup History Quiet Execution WidthEnabled.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 before_tokens before_stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view WidthEnabled.
 have[actual[Recorded Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k states tokens stores(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)owner Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Slot.
 rewrite At in Recorded. injection Recorded as Same. subst actual.
 have[FU CapturedData]:=CompressedMemoryDataPointFormatStore.CompressedMemoryDataPointFormatStore.same_link_old_format_data choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]owner issue op Initialize Along Link Head Token At Slot Valid StoreKind Selected.
 have Data:=MemoryDataPointOldHead.MemoryDataPointOldHead.same_link_old_head_data choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]Link Head Evaluate Valid.
 have Source:=CompressedMemoryStoreOperandFromPacket.CompressedMemoryStoreOperandFromPacket.actual_operand choices cycle older i0 s0 i1 s1 before_tokens before_stores events before after owner op issue StoreKind Ledger Evaluate Slot Selected IH At FU.
 rewrite Data CapturedData Source.
 exact(CompressedMemoryRequestPayload.CompressedMemoryRequestPayload.format_reference view op StoreKind Selected Compatible).

Qed.
End Actual.
End IMCExceptionCompressedStoreDataStep.
