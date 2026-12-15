From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemoryDecodeSelection CompressedMemoryRecordedFields CompressedMemoryLsuInputFields CompressedMemoryImmediateFields ReferenceCompressedMemoryReadFields ReferenceCompressedMemoryImmediate RFPhaseDirectReadBridge EXMemoryCheckerIssueWord EXMemoryCapturedAddress EXMemoryReportJointWitness EXMemoryReportJointHistory DUTMemoryReportAddressOwnerStep DUTMemoryReportWidthOwnerExecution ReferenceRFEventReads EXFunctionHistoryRaw EXWBCheckerOrderedHistory EXFunctionHistory ReferenceSLLWGuardExclusion ReferenceRFIndexedReadBindings ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone DUTImmediatePayloadFormats CompressedMemorySameLedgerAddress.
Module CompressedMemoryAddressFromRecordedPacket.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_captured_address choices k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner issue captured op:
 ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue ->
 Store.acc 8337%num issue=from_nat 3 1 ->
 DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured=
 LoCircuit.LoCircuit.fit(Fuint 39)(LoFirrtl.addB_ext(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue))(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8323%num issue))) ->
 DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured=
 LoCircuit.LoCircuit.fit(Fuint 39)(LoFirrtl.addB_ext(LoCircuit.LoCircuit.fit(Fuint 64)(CompressedMemorySameLedgerAddress.CompressedMemorySameLedgerAddress.reference_base op(ActualRegisterLane.ActualRegisterLane.lane_store after)))(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))).
Proof.
 move=>Ledger Evaluate Slot Selected IH Recorded Unit Address.
 have[other[At Reads]]:=RFPhaseDirectReadBridge.RFPhaseDirectReadBridge.reads_from_before choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot IH.
 rewrite Recorded in At. injection At as Same. subst other.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 have[actual[ActualAt Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k.+1 s1 _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)owner Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_root after)Slot.
 rewrite Recorded in ActualAt. injection ActualAt as Same. subst actual.
 have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction after op Selected.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op)after(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_member op)(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.selected_compare after op Selected).
 rewrite Decode Word(low_low _(Logic.eq_refl true:32<=32))in Match.
 have Pattern:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.from_low_match op _ Match.
 have[Kind[DataKind[Index[DataIndex Immediate]]]]:=CompressedMemoryRecordedFields.CompressedMemoryRecordedFields.recorded_memory_fields choices k.+1 s1 _ _ Origin owner issue op Recorded Unit Pattern.
 have Left:=Reads false Kind.
 change(Store.acc 8326%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8099%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store after))in Left.
 rewrite Index in Left.
 have IndexWord:CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op(Store.acc 8378%num issue)=CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after))by rewrite Word CompressedMemorySameLedgerAddress.CompressedMemorySameLedgerAddress.source_low32.
 rewrite IndexWord in Left.
 have Read:=CompressedMemorySameLedgerAddress.CompressedMemorySameLedgerAddress.reference_read after op Selected.
 have LeftMatch:LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(CompressedMemorySameLedgerAddress.CompressedMemorySameLedgerAddress.reference_base op(ActualRegisterLane.ActualRegisterLane.lane_store after))by rewrite Left Read ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have RefImmediate:=ReferenceCompressedMemoryImmediate.ReferenceCompressedMemoryImmediate.actual_immediate after op Selected.
 have RightMatch:LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8323%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store after))by rewrite Immediate RefImmediate Word CompressedMemorySameLedgerAddress.CompressedMemorySameLedgerAddress.immediate_low32.
 by rewrite Address LeftMatch RightMatch.
Qed.
End CompressedMemoryAddressFromRecordedPacket.
