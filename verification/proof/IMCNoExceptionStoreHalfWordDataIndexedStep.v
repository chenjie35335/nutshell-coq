From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFOperandIndexedSelectedRead RFOperandIndexedReadBridge IMCNoExceptionExecutionDomain EXMemoryIMCNoExceptionFinalOldHead.
From NutProof Require MemoryZeroStoreInstruction ReferenceMemoryActiveInstruction EXMemoryCheckerIssueWord EXMemoryObservedOldHead MemoryDataPointOldHead MemoryDataPointFormatStore MemoryStoreNarrowFormat MemoryStoreDataAssertionBridge ReferenceMemoryHalfWordZeroWrite MemoryStoreDataEnableWidthGate RFPhaseDirectSelectedRead ReferenceMemoryStoreSourceIndex DUTMemoryStoreRegisterSourceIssue.
Module IMCNoExceptionStoreHalfWordDataIndexedStep.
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
Theorem supported_half_low_zero_data inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 15 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 16 ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9124%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Enabled Pattern Low IH.
 have WidthEnabled:=MemoryStoreDataEnableWidthGate.MemoryStoreDataEnableWidthGate.data_enable_width_enable view Enabled.
 have[owner[issue[captured[old[Link[Head[Token[Slot At]]]]]]]]:=EXMemoryIMCNoExceptionFinalOldHead.EXMemoryIMCNoExceptionFinalOldHead.write_enabled_old_head k view inputs initial tokens stores entry labels cache query output Initialize Along Scope Execution WidthEnabled.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 before_tokens before_stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view WidthEnabled.
 have[actual[Recorded Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k states tokens stores(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)owner Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Slot.
 rewrite At in Recorded. injection Recorded as Same. subst actual.
 have[Checker[Unblocked Decoded]]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked view(or_introl Valid).
 have IssuePattern:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue).
 { exists 1. split;first reflexivity. unfold MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern in Pattern|-*. rewrite Decoded Word(low_low _ (leqnn 32))in Pattern. exact Pattern. }
 have[FU CapturedData]:=MemoryDataPointFormatStore.MemoryDataPointFormatStore.same_link_old_format_data choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]owner issue true false Initialize Along Link Head Token At Slot Valid Pattern.
 have Data:=MemoryDataPointOldHead.MemoryDataPointOldHead.same_link_old_head_data choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]Link Head Evaluate Valid.
 have RefData:=ReferenceMemoryHalfWordZeroWrite.ReferenceMemoryHalfWordZeroWrite.half_low_zero view Pattern Low.
 have[ex1[wb1[ex2[wb2[Flags Rest]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores Origin owner issue At.
 have[Kind DUTIndex]:=DUTMemoryStoreRegisterSourceIssue.DUTMemoryStoreRegisterSourceIssue.recorded_store_register_source choices k states tokens stores Origin owner issue At FU IssuePattern.
 have Ordinary:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) by exists 1;exact(conj(erefl true)Pattern).
 have RefIndex:=ReferenceMemoryStoreSourceIndex.ReferenceMemoryStoreSourceIndex.actual_store_source view Ordinary Checker.
 have Index:Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8098%num issue.
 { rewrite RefIndex DUTIndex Decoded Word. unfold extract. by rewrite(low_low _ (erefl true:25<= 32)). }
 have Wanted:EXIssueOperandSelection.EXIssueOperandSelection.source_index true issue=to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { unfold EXIssueOperandSelection.EXIssueOperandSelection.source_index. cbn[ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]. by rewrite -Index. }
 have SourceIH:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(EXIssueOperandSelection.EXIssueOperandSelection.source_index true issue)(ActualFlatEdgeView.ActualFlatEdgeView.view_state before).
 { by rewrite Wanted. }
 have Read:=RFOperandIndexedSelectedRead.RFOperandIndexedSelectedRead.selected_read_from_before_indexed choices cycle older i0 s0 i1 s1 before_tokens before_stores events Ledger before after owner issue ex1 wb1 ex2 wb2 true Evaluate Slot At Flags Kind Index SourceIH.
 have Selected:=RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.recorded_right_selected choices k states tokens stores Origin owner issue ex1 wb1 ex2 wb2 At Flags Kind.
 rewrite Selected in Read.
 have FitRef:LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite -Read ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 rewrite FitRef in Low.
 have Zero:DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format true false(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue))=zeros 64.
 { apply MemoryStoreNarrowFormat.MemoryStoreNarrowFormat.zero_format. split;first reflexivity. by rewrite Read. }
 by rewrite Data CapturedData Zero RefData.
Qed.
Theorem supported_half_low_zero_assert79 inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 15 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 16 ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(LoFormalExpr.LoFormalExpr.Cycle k)states.
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Pattern Low IH.
 apply(MemoryStoreDataAssertionBridge.MemoryStoreDataAssertionBridge.write_from_data_equality view).
 move=>Enabled.
 exact(supported_half_low_zero_data inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Pattern Low IH).
Qed.
End Actual.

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
Theorem supported_word_low_zero_data inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 31 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 32 ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 Store.acc 9124%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Enabled Pattern Low IH.
 have WidthEnabled:=MemoryStoreDataEnableWidthGate.MemoryStoreDataEnableWidthGate.data_enable_width_enable view Enabled.
 have[owner[issue[captured[old[Link[Head[Token[Slot At]]]]]]]]:=EXMemoryIMCNoExceptionFinalOldHead.EXMemoryIMCNoExceptionFinalOldHead.write_enabled_old_head k view inputs initial tokens stores entry labels cache query output Initialize Along Scope Execution WidthEnabled.
 have Later:=ledger_next choices cycle older i0 s0 i1 s1 before_tokens before_stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices cycle.+1 s1 _ _ _ Later.
 have Valid:=MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view WidthEnabled.
 have[actual[Recorded Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k states tokens stores(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)owner Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Slot.
 rewrite At in Recorded. injection Recorded as Same. subst actual.
 have[Checker[Unblocked Decoded]]:=ReferenceMemoryActiveInstruction.ReferenceMemoryActiveInstruction.active_instruction_unblocked view(or_introl Valid).
 have IssuePattern:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue).
 { exists 2. split;first reflexivity. unfold MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern in Pattern|-*. rewrite Decoded Word(low_low _ (leqnn 32))in Pattern. exact Pattern. }
 have[FU CapturedData]:=MemoryDataPointFormatStore.MemoryDataPointFormatStore.same_link_old_format_data choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]owner issue false true Initialize Along Link Head Token At Slot Valid Pattern.
 have Data:=MemoryDataPointOldHead.MemoryDataPointOldHead.same_link_old_head_data choices inputs initial old(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view tokens stores entry labels cache query output)captured[::]Link Head Evaluate Valid.
 have RefData:=ReferenceMemoryHalfWordZeroWrite.ReferenceMemoryHalfWordZeroWrite.word_low_zero view Pattern Low.
 have[ex1[wb1[ex2[wb2[Flags Rest]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores Origin owner issue At.
 have[Kind DUTIndex]:=DUTMemoryStoreRegisterSourceIssue.DUTMemoryStoreRegisterSourceIssue.recorded_store_register_source choices k states tokens stores Origin owner issue At FU IssuePattern.
 have Ordinary:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) by exists 2;exact(conj(erefl true)Pattern).
 have RefIndex:=ReferenceMemoryStoreSourceIndex.ReferenceMemoryStoreSourceIndex.actual_store_source view Ordinary Checker.
 have Index:Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8098%num issue.
 { rewrite RefIndex DUTIndex Decoded Word. unfold extract. by rewrite(low_low _ (erefl true:25<= 32)). }
 have Wanted:EXIssueOperandSelection.EXIssueOperandSelection.source_index true issue=to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { unfold EXIssueOperandSelection.EXIssueOperandSelection.source_index. cbn[ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]. by rewrite -Index. }
 have SourceIH:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(EXIssueOperandSelection.EXIssueOperandSelection.source_index true issue)(ActualFlatEdgeView.ActualFlatEdgeView.view_state before).
 { by rewrite Wanted. }
 have Read:=RFOperandIndexedSelectedRead.RFOperandIndexedSelectedRead.selected_read_from_before_indexed choices cycle older i0 s0 i1 s1 before_tokens before_stores events Ledger before after owner issue ex1 wb1 ex2 wb2 true Evaluate Slot At Flags Kind Index SourceIH.
 have Selected:=RFSelectedRegisterRightReadAgreement.RFSelectedRegisterRightReadAgreement.recorded_right_selected choices k states tokens stores Origin owner issue ex1 wb1 ex2 wb2 At Flags Kind.
 rewrite Selected in Read.
 have FitRef:LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite -Read ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 rewrite FitRef in Low.
 have Zero:DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format false true(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue))=zeros 64.
 { apply MemoryStoreNarrowFormat.MemoryStoreNarrowFormat.zero_format. split;first reflexivity. by rewrite Read. }
 by rewrite Data CapturedData Zero RefData.
Qed.
Theorem supported_word_low_zero_assert79 inputs initial entry labels cache query output:
 ledger_history choices cycle s0 before_tokens before_stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]previous edge_inputs false=Some states ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 31 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 32 ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation(to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(LoFormalExpr.LoFormalExpr.Cycle k)states.
Proof.
 move=>Ledger Initialize Along Scope Execution Evaluate Pattern Low IH.
 apply(MemoryStoreDataAssertionBridge.MemoryStoreDataAssertionBridge.write_from_data_equality view).
 move=>Enabled.
 exact(supported_word_low_zero_data inputs initial entry labels cache query output Ledger Initialize Along Scope Execution Evaluate Enabled Pattern Low IH).
Qed.
End Actual.
End IMCNoExceptionStoreHalfWordDataIndexedStep.
