From NutProof Require IMCExceptionMemoryOwner IMCExceptionFinalOldHead IMCExceptionMemoryBranch.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFOperandIndexedSelectedRead RFOperandIndexedReadBridge FrontendIMCLegalInstructionDomain.
From NutProof Require DUTMemoryStoreRecordedFields ReferenceMemoryStoreLeftIndex MemoryAddressPointSource MemoryStoreAddressPointOldHead MemoryStoreAddressEnableWidthGate DUTMemoryReportAddressRoute DUTMemoryRequestAddress MemoryZeroStoreInstruction ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord EXMemoryObservedOldHead MemoryDataPointOldHead MemoryDataPointDoubleStore MemoryStoreDataAssertionBridge ReferenceMemoryStoreDoubleActiveData MemoryStoreDataEnableWidthGate RFPhaseDirectSelectedRead ReferenceMemoryStoreSourceIndex DUTMemoryStoreRegisterSourceIssue.
Module IMCExceptionStoreVirtualAddressIndexedStep.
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
Theorem supported_store_virtual_address inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) k (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9128%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format(LoCircuit.LoCircuit.fit(Fuint 39)(LoCircuit.LoCircuit.fit(Fuint 64)(LoFirrtl.addB_ext(Store.acc 20102%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))).
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Enabled Pattern IH.
 have WidthEnabled:=MemoryStoreAddressEnableWidthGate.MemoryStoreAddressEnableWidthGate.address_enable_width_enable view Enabled.
 have [Legal [Startup [History Case]]]:=Scope.
 have Quiet:=IMCExceptionMemoryBranch.IMCExceptionMemoryBranch.write view Case WidthEnabled.
 have[owner[issue[captured[old[Link[Head[Token[Slot At]]]]]]]]:=IMCExceptionFinalOldHead.IMCExceptionFinalOldHead.write_enabled_old_head k view inputs initial tokens stores entry labels cache query output Initialize Along Legal Startup History Quiet Execution WidthEnabled.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 before_tokens before_stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view WidthEnabled.
 have[actual[Recorded Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k states tokens stores(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)owner Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Slot.
 rewrite At in Recorded. injection Recorded as Same. subst actual.
 have[Checker[Unblocked Decoded]]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked view(or_introl Valid).
 have IssuePattern:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue).
 { destruct Pattern as[size[Bound Match]]. exists size. split;first exact Bound.
   unfold MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern in Match|-*.
   rewrite Decoded Word(low_low _ (leqnn 32))in Match. exact Match. }
 have[FU Captured]:=MemoryAddressPointSource.MemoryAddressPointSource.same_link_old_address_source MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]owner issue Initialize Along Link Head Token At.
 have Address:=MemoryStoreAddressPointOldHead.MemoryStoreAddressPointOldHead.same_link_old_head_address choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]Link Head Evaluate Valid.
 have[Kind[DUTIndex Imm]]:=DUTMemoryStoreRecordedFields.DUTMemoryStoreRecordedFields.recorded_store_fields choices k states tokens stores Origin owner issue At FU IssuePattern.
 have RefIndex:=ReferenceMemoryStoreLeftIndex.ReferenceMemoryStoreLeftIndex.actual_store_left_source view Pattern Checker.
 have Index:Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8099%num issue.
 { rewrite RefIndex DUTIndex Decoded Word. unfold extract. by rewrite(low_low _ (erefl true:20<= 32)). }
 have[ex1[wb1[ex2[wb2[Flags Rest]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores Origin owner issue At.
 have Wanted:EXIssueOperandSelection.EXIssueOperandSelection.source_index false issue=to_nat(Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { unfold EXIssueOperandSelection.EXIssueOperandSelection.source_index. cbn[ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]. by rewrite -Index. }
 have SourceIH:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(EXIssueOperandSelection.EXIssueOperandSelection.source_index false issue)(ActualFlatEdgeView.ActualFlatEdgeView.view_state before).
 { by rewrite Wanted. }
 have Read:=RFOperandIndexedSelectedRead.RFOperandIndexedSelectedRead.selected_read_from_before_indexed choices cycle older i0 s0 i1 s1 before_tokens before_stores events Ledger before after owner issue ex1 wb1 ex2 wb2 false Evaluate Slot At Flags Kind Index SourceIH.
 have Selected:=RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.recorded_left_selected choices k states tokens stores Origin owner issue ex1 wb1 ex2 wb2 At Flags Kind.
 rewrite Selected in Read.
 have CurrentImm:DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 8378%num issue)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s_payload.
   rewrite Decoded Word /extract(low_low _ (erefl true:12<= 32))(low_low _ (erefl true:32<= 32)). reflexivity. }
 have ImmWidth:size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))= 64.
 { rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50209 _). }
 rewrite Address. unfold EXMemoryReportQueueStoreAddress.EXMemoryReportQueueStoreAddress.captured_address_value.
 rewrite Captured Read Imm CurrentImm(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ImmWidth) DUTMemoryRequestAddress.DUTMemoryRequestAddress.fit39_over64. reflexivity.
Qed.
End Actual.
End IMCExceptionStoreVirtualAddressIndexedStep.
