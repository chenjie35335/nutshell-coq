From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemoryCapturedReferenceWidth CompressedMemoryRequestPayload.
From NutProof Require MemoryDataPointOldHead EXMemoryCapturedFormatData EXMemoryTraceQueueLegal MemoryCapturedFormatReferenceWidth EXMemoryStoreQueueKinds EXMemoryHeadReferenceWidth.
Module CompressedMemoryDataPointFormatStore.
Theorem same_link_old_format_data choices inputs initial (old current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured tail owner issue op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)old current ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=Some captured::tail ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 is_zero(Store.acc 8774%num(MemoryDataPointOldHead.MemoryDataPointOldHead.point_store current))=false ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(MemoryDataPointOldHead.MemoryDataPointOldHead.point_store current))=false ->
 Store.acc 8337%num issue=from_nat 3 1 /\ DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.captured_data captured=DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format(CompressedMemoryRequestPayload.CompressedMemoryRequestPayload.wide op)true(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)).
Proof.
 move=> Initialize Along Link Head Token At Slot Valid StoreKind Selected.
 destruct Link as[k previous0 i0 s0 i1 s1 tokens stores entry labels cache query output before after Execution Prefix TraceNext].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in Head, At, Slot, Valid, Selected.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Queue:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_queue_history _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Member:List.In(Some captured)labels by rewrite Head;left.
 have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k s0 tokens stores entry labels captured Queue Member.
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound choices stores captured owner Witness Token.
 have OldAt:stores owner=Some issue.
 { rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k _ stores owner(ltn_trans Bound Age))in At. exact At. }
 have Labels:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_labels_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have All:=proj1(List.Forall_forall(EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))labels)Labels.
 have Reached:=All(Some captured)Member captured erefl.
 have Legal:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_legal_labels _ _ _ _ _ _ _ _ _ _ _ _ _ Initialize Along Trace captured Member.
 have NextLegal:=EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.legal_payload_record_issue choices k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores captured Witness Age Legal.
 have NextPipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ TraceNext.
 have NextOrigin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ NextPipeline.
 have SameOwner:EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured by rewrite Slot Token.
 have Width:=CompressedMemoryCapturedReferenceWidth.CompressedMemoryCapturedReferenceWidth.actual_width MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k.+1 s1 _ _ _ _ _ after captured op NextOrigin NextLegal SameOwner Valid Selected.
 have Number:CompressedMemoryReceiptWidth.CompressedMemoryReceiptWidth.width op=DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width(CompressedMemoryRequestPayload.CompressedMemoryRequestPayload.wide op)true.
 { destruct op;try discriminate StoreKind;reflexivity. }
 rewrite Number in Width.
 have Kinds:=EXMemoryStoreQueueKinds.EXMemoryStoreQueueKinds.history_write_labels choices k s0 tokens stores entry labels Queue.
 have WriteFact:EXMemoryStoreQueueKinds.EXMemoryStoreQueueKinds.is_write(Some captured):=(proj1(List.Forall_forall _ _)Kinds)(Some captured)Member.
 destruct WriteFact as[actual[Equal Write]]. injection Equal as Same. subst actual. rewrite Write in Width.
 exact(EXMemoryCapturedFormatData.EXMemoryCapturedFormatData.witnessed_format_data choices inputs initial stores captured owner issue(CompressedMemoryRequestPayload.CompressedMemoryRequestPayload.wide op)true Initialize Along Witness Reached Token OldAt Width).
Qed.
End CompressedMemoryDataPointFormatStore.
