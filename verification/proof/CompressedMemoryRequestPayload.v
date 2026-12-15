From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCapturedFormatData DUTMemoryStoreFormatData DUTMemoryReportWidthMap DUTMemoryReportWidthOwnerStep DUTMemoryReportDataOwnerStep ReferenceCompressedMemoryDataRead CompressedMemoryDecodeSelection CompressedMemoryRecordedFields CompressedMemoryLsuInputFields CompressedMemoryImmediateFields ReferenceCompressedMemoryReadFields ReferenceCompressedMemoryImmediate RFPhaseDirectReadBridge EXMemoryCheckerIssueWord EXMemoryCapturedAddress EXMemoryReportJointWitness EXMemoryReportJointHistory DUTMemoryReportAddressOwnerStep DUTMemoryReportWidthOwnerExecution ReferenceRFEventReads EXFunctionHistoryRaw EXWBCheckerOrderedHistory EXFunctionHistory ReferenceSLLWGuardExclusion ReferenceRFIndexedReadBindings ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone DUTImmediatePayloadFormats.
From NutProof Require CompressedMemorySameLedgerData ReferenceCompressedMemoryPayload CompressedMemoryFullBusCompatibility MemoryStoreFullBusFormatCompatibility MemoryStoreFormatProjection.
Module CompressedMemoryRequestPayload.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition wide op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSDSP=>true|_=>false end.
Definition compatible op source:Prop:=match op with
 |CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW=>extract 63 32 source=extract 31 0 source
 |CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSWSP=>extract 31 0 source=zeros 32
 |_=>True end.
Theorem format_reference {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 compatible op(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format(wide op)true(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. destruct op;move=>Store Selected Compatible;try discriminate Store.
 - rewrite (proj2(CompressedMemoryFullBusCompatibility.CompressedMemoryFullBusCompatibility.csw_iff _)Compatible)
   (ReferenceCompressedMemoryPayload.ReferenceCompressedMemoryPayload.payload_CSW view Selected)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - rewrite MemoryStoreFormatProjection.MemoryStoreFormatProjection.format_selected /MemoryStoreFormatProjection.MemoryStoreFormatProjection.selected
   (ReferenceCompressedMemoryPayload.ReferenceCompressedMemoryPayload.payload_CSD view Selected)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - rewrite (proj2(CompressedMemoryFullBusCompatibility.CompressedMemoryFullBusCompatibility.cswsp_iff _)Compatible)
   (ReferenceCompressedMemoryPayload.ReferenceCompressedMemoryPayload.payload_CSWSP view Selected)
   (MemoryStoreFullBusFormatCompatibility.MemoryStoreFullBusFormatCompatibility.extract_fit 31 _ Logic.eq_refl). reflexivity.
 - rewrite MemoryStoreFormatProjection.MemoryStoreFormatProjection.format_selected /MemoryStoreFormatProjection.MemoryStoreFormatProjection.selected
   (ReferenceCompressedMemoryPayload.ReferenceCompressedMemoryPayload.payload_CSDSP view Selected)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Theorem actual_request_payload choices inputs initial k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner captured op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->
 ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores captured ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured) ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width true(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7(DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width(wide op)true) ->
 compatible op(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)(ActualRegisterLane.ActualRegisterLane.lane_store after))) ->
 DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.captured_data captured=Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 move=>StoreKind Ledger Evaluate Slot Selected IH Initialize Along Witness Reached Token Width Compatible.
 have Captured:=CompressedMemorySameLedgerData.CompressedMemorySameLedgerData.actual_captured_store_data choices inputs initial k older i0 s0 i1 s1 tokens stores events before after owner captured op(wide op)true StoreKind Ledger Evaluate Slot Selected IH Initialize Along Witness Reached Token Width.
 rewrite Captured. exact(format_reference after op StoreKind Selected Compatible).
Qed.
Print Assumptions format_reference.
Print Assumptions actual_request_payload.
End CompressedMemoryRequestPayload.
