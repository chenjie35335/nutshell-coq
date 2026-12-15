From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceCompressedMemoryDataRead CompressedMemoryDecodeSelection CompressedMemoryRecordedFields CompressedMemoryLsuInputFields RFPhaseDirectReadBridge EXMemoryCheckerIssueWord ReferenceRFEventReads EXFunctionHistoryRaw EXWBCheckerOrderedHistory EXFunctionHistory ReferenceSLLWGuardExclusion ReferenceRFIndexedReadBindings ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone.
Module CompressedMemoryStoreOperandFromPacket.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem actual_operand choices k older i0 s0 i1 s1 tokens stores events
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner op issue:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->
 ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue ->
 Store.acc 8337%num issue=from_nat 3 1 ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceCompressedMemoryDataRead.ReferenceCompressedMemoryDataRead.data_read op)(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>StoreKind Ledger Evaluate Slot Selected IH Given Unit.
 have[actual[Actual Reads]]:=RFPhaseDirectReadBridge.RFPhaseDirectReadBridge.reads_from_before choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot IH.
 have Same:actual=issue by congruence. subst actual. have At:=Given.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin _ _ _ _ _ _ Ledger.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner.
 { have Gate:=Slot. change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Gate.
   case:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Gate;[exact Gate|discriminate Gate]. }
 have[last[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have Recorded:stores owner=Some issue.
 { have Saved:=At. rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores _ owner BoundWB WB)in Saved. exact Saved. }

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
 by rewrite Right Read ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End CompressedMemoryStoreOperandFromPacket.
