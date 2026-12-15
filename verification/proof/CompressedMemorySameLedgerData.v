From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCapturedFormatData DUTMemoryStoreFormatData DUTMemoryReportWidthMap DUTMemoryReportWidthOwnerStep DUTMemoryReportDataOwnerStep ReferenceCompressedMemoryDataRead CompressedMemoryDecodeSelection CompressedMemoryRecordedFields CompressedMemoryLsuInputFields CompressedMemoryImmediateFields ReferenceCompressedMemoryReadFields ReferenceCompressedMemoryImmediate RFPhaseDirectReadBridge EXMemoryCheckerIssueWord EXMemoryCapturedAddress EXMemoryReportJointWitness EXMemoryReportJointHistory DUTMemoryReportAddressOwnerStep DUTMemoryReportWidthOwnerExecution ReferenceRFEventReads EXFunctionHistoryRaw EXWBCheckerOrderedHistory EXFunctionHistory ReferenceSLLWGuardExclusion ReferenceRFIndexedReadBindings ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone DUTImmediatePayloadFormats.
Module CompressedMemorySameLedgerData.
Definition reference_base op store:=Store.acc(ReferenceCompressedMemoryReadFields.ReferenceCompressedMemoryReadFields.base_read op)store.
Lemma source_low32 op word:CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op(low 32 word)=CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op word.
Proof. destruct op;unfold CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index;rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 32 _ Logic.eq_refl);reflexivity. Qed.
Lemma immediate_low32 op word:CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.immediate op(low 32 word)=CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.immediate op word.
Proof. destruct op;unfold CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.immediate,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp_payload;
 rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 10 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 5 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 6 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 5 5 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 4 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 3 2 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 9 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 8 7 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ Logic.eq_refl);reflexivity. Qed.
Lemma reference_read {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 reference_base op(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ReferenceCompressedMemoryReadFields.ReferenceCompressedMemoryReadFields.actual_base_read view op). Qed.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* A genuine retained request supplies FU1 via the ordinary LD address
   witness. The only value relation used is the preceding RF induction
   hypothesis of this same ledger. No operand or final-address premise. *)
Theorem actual_store_operand choices inputs initial k older i0 s0 i1 s1 tokens stores events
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
 exists issue,stores owner=Some issue /\
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>StoreKind Ledger Evaluate Slot Selected IH Initialize Along Witness Reached Token.
 have[issue[At Reads]]:=RFPhaseDirectReadBridge.RFPhaseDirectReadBridge.reads_from_before choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot IH.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Ledger.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner.
 { have Gate:=Slot. change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Gate.
   case:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Gate;[exact Gate|discriminate Gate]. }
 have[last[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have Recorded:stores owner=Some issue.
 { have Saved:=At. rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores _ owner BoundWB WB)in Saved. exact Saved. }
 have[Unit Address]:=EXMemoryCapturedAddress.EXMemoryCapturedAddress.witnessed_address choices inputs initial stores captured owner issue Initialize Along Witness Reached Token Recorded.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Later.
 have[other[OtherAt Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k.+1 s1 _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)owner Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_root after)Slot.
 rewrite At in OtherAt. injection OtherAt as Same. subst other.
 have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction after op Selected.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op)after(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_member op)(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.selected_compare after op Selected).
 rewrite Decode Word(low_low _(Logic.eq_refl true:32<=32))in Match.
 have Pattern:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.from_low_match op _ Match.
 have[Kind[DataKind[Index[DataIndex Immediate]]]]:=CompressedMemoryRecordedFields.CompressedMemoryRecordedFields.recorded_memory_fields choices k s0 tokens stores History owner issue op Recorded Unit Pattern.
 rewrite StoreKind in DataKind. change(Store.acc 8102%num issue=[::false])in DataKind.
 have Right:=Reads true DataKind.
 change(Store.acc 8325%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8098%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store after))in Right.
 rewrite DataIndex in Right.
 have DataLow:CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index op(low 32(Store.acc 8378%num issue))=CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index op(Store.acc 8378%num issue).
 { destruct op;unfold CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index;rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 32 _ Logic.eq_refl) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ Logic.eq_refl);reflexivity. }
 have IndexWord:CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index op(Store.acc 8378%num issue)=CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after))by rewrite Word DataLow.
 rewrite IndexWord in Right.
 have Read:=ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.actual_data_read after op StoreKind Selected.
 exists issue. split;first exact Recorded. by rewrite Right Read ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
(* Captured width is an internal retained-request fact, discharged by the
   memory-width correspondence. It is not an extra run-domain condition. *)
Theorem actual_captured_store_data choices inputs initial k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner captured op a b:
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
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width true(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7(DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b) ->
 DUTMemoryReportDataOwnerStep.DUTMemoryReportDataOwnerStep.captured_data captured=
 DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format a b(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)(ActualRegisterLane.ActualRegisterLane.lane_store after))).
Proof.
 move=>StoreKind Ledger Evaluate Slot Selected IH Initialize Along Witness Reached Token Width.
 have[issue[Recorded Data]]:=actual_store_operand choices inputs initial k older i0 s0 i1 s1 tokens stores events before after owner captured op StoreKind Ledger Evaluate Slot Selected IH Initialize Along Witness Reached Token.
 have[_ Captured]:=EXMemoryCapturedFormatData.EXMemoryCapturedFormatData.witnessed_format_data choices inputs initial stores captured owner issue a b Initialize Along Witness Reached Token Recorded Width.
 by rewrite Captured Data.
Qed.
Print Assumptions actual_store_operand.
Print Assumptions actual_captured_store_data.
End CompressedMemorySameLedgerData.
