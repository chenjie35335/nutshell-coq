From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CompressedMemoryDecodeSelection ReferenceSLLWGuardExclusion CompressedStoreRFPhaseHold WBRecordedNoWrite CompressedStoreRecordedNoWrite EXMemoryCheckerIssueWord EXMemoryReportJointWitness EXFunctionHistoryRaw PipelineResetCoherence ReferenceInstructionNormalization EXTokenHistoryValidity.
Module CompressedStoreOwnerRFPhaseHold.
Theorem surviving_checker_store_controls choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists issue,EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner /\stores owner=Some issue /\
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 8378%num issue) /\
 is_zero(Store.acc 8144%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true /\
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false].
Proof.
 move=>History Evaluate Slot StoreKind Selected. have SavedSlot:=Slot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens]in Slot.
 case Reset:(is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))in Slot;last discriminate Slot.
 have WB:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner by exact Slot.
 have[PhysReset WBReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have PhysicalReset:is_zero(Store.acc 8144%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { rewrite PhysReset -WBReset. exact Reset. }
 have Next:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Evaluate.
 have[issue[At Word]]:=EXMemoryCheckerIssueWord.EXMemoryCheckerIssueWord.actual_checker_issue_word choices k.+1 s1 _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)owner Next(ActualFlatEdgeView.ActualFlatEdgeView.view_root after)SavedSlot.
 have[Valid Decoded]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction after op Selected.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_row op)after(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.ref_member op)(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.selected_compare after op Selected).
 rewrite Decoded Word(low_low _(Logic.eq_refl true:32<=32))in Match.
 have IssuePattern:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.from_low_match op _ Match.
 have[last[_[_[BoundWB Rest]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores History).
 rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens)owner BoundWB WB)in At.
 have Raw:=CompressedStoreRecordedNoWrite.CompressedStoreRecordedNoWrite.recorded_no_write choices k s0 tokens stores History owner issue op At StoreKind IssuePattern.
 have NoWrite:=WBRecordedNoWrite.WBRecordedNoWrite.same_history_wb_no_write choices k s0 tokens stores History older i0 before owner issue WB At Raw.
 exists issue. exact(conj WB(conj At(conj IssuePattern(conj PhysicalReset NoWrite)))).
Qed.
Theorem store_owner_phase_hold choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>History Evaluate Slot RefReset StoreKind Selected Prior.
 have[issue[WB[At[Ordinary[Reset NoWrite]]]]]:=surviving_checker_store_controls choices k older i0 s0 i1 s1 tokens stores before after owner op History Evaluate Slot StoreKind Selected.
 exact(CompressedStoreRFPhaseHold.CompressedStoreRFPhaseHold.store_phase_hold choices _ _ _ _ _ _ _ before after op Reset NoWrite RefReset StoreKind Selected Prior).
Qed.
Theorem observed_store_phase_hold choices k older i0 s0 i1 s1 tokens stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>History Evaluate RefReset StoreKind Selected Prior.
 have Next:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Evaluate.
 have[_[_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k.+1 s1 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Next)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 have[Active _]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction after op Selected.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Valid.
 change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))= ~~is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store after)))in Valid.
 rewrite Active in Valid.
 destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))as[owner|]eqn:Slot;last discriminate Valid.
 exact(store_owner_phase_hold choices k older i0 s0 i1 s1 tokens stores before after owner op History Evaluate Slot RefReset StoreKind Selected Prior).
Qed.
Print Assumptions surviving_checker_store_controls.
Print Assumptions store_owner_phase_hold.
Print Assumptions observed_store_phase_hold.
End CompressedStoreOwnerRFPhaseHold.
