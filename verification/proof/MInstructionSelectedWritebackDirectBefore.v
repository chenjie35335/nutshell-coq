From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerPastWritebackDirectBefore WBIssueStoreOrigin MInstructionRecordedWritebackFields CheckerBitwiseWritebackDestination MDURawWriteIntent MDUResultWriteback EXWriteEnableHistory EXTokenHistoryValidity EffectiveWriteIntent ReferenceMInstructionFields.
Module MInstructionSelectedWritebackDirectBefore.






Lemma reference_recorded_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op owner issue:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 2 ->
 Store.acc 8332%num issue=Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 8333%num issue=[::true] /\Store.acc 8337%num issue=from_nat 3 2.
Proof.
 move=>Slot At Active InputFU.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 8378%num issue))in Instruction.
 have[_[_ Normalize]]:=ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction view op Active.
 have Match:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.selected_pattern(ReferenceMInstructionFields.ReferenceMInstructionFields.row op)view(ReferenceMInstructionFields.ReferenceMInstructionFields.member op)Active.
 rewrite ReferenceMInstructionFields.ReferenceMInstructionFields.mask_identity ReferenceMInstructionFields.ReferenceMInstructionFields.literal_identity Normalize Instruction MscratchInstructionFields.MscratchInstructionFields.checker_expression_low
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 32)) !(low_low _ (Logic.eq_refl true:32<=64))in Match.
 have Pattern:=ReferenceMInstructionFields.ReferenceMInstructionFields.pattern_from_low_match op _ Match.
 have[RD[Write[Function FU]]]:=MInstructionRecordedWritebackFields.MInstructionRecordedWritebackFields.recorded_fields choices k states tokens stores History op owner issue At InputFU Pattern.
 have Target:=ReferenceMInstructionFields.ReferenceMInstructionFields.destination_field view op Active.
 rewrite Instruction(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 11 7 Logic.eq_refl)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 64 _ Logic.eq_refl)in Target.
 exact(conj(Logic.eq_trans RD(Logic.eq_sym Target))(conj Write FU)).
Qed.
Theorem same_owner_selected_direct_before choices k older i0 s0 i1 s1 tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 exists issue cycle previous a0 t0 a1 slots origin
 (ex_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous a0 t0)
 (mid_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)t0 a1 s0),
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]t0 a1 false=Some s0 /\
 ActualFlatEdgeView.ActualFlatEdgeView.view_state before=ActualFlatEdgeView.ActualFlatEdgeView.view_state mid_view /\k=cycle.+1 /\stores owner=Some issue /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle t0 slots origin /\origin owner=Some issue /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token slots=Some owner /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 s0(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)(EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)origin) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)=Some owner /\
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 2 /\
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after) /\
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] /\
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41693%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)).
Proof.
 move=>EvaluateAfter Slot Active WBFU.
 have[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[Past[EXSlot[Preserve[MidHistory[WBSlot[CurrentWB IgnoredALUData]]]]]]]]]]]]]]]]]]:=CheckerPastWritebackDirectBefore.CheckerPastWritebackDirectBefore.checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner EvaluateAfter Slot.
 have[issue At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices k s0 tokens stores History owner CurrentWB.
 have PastAt:origin owner=Some issue by rewrite -Preserve.
 have CurrentHistory:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History EvaluateAfter.
 have[last[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have CurrentAt:EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue.
 { rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner BoundWB CurrentWB). exact At. }
 have Capture:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have[CapturedFU[WBTarget WBEnable]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous a0 t0 a1 s0 ex_view mid_view Capture.
 have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store before=ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have MidFU:Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=from_nat 3 2 by rewrite -SameStore.
 have Width:size(Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view))= 3 by rewrite DUTIssueControlContract.DUTIssueControlContract.observed_fu ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width)in CapturedFU.
 have EXFU:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 2 by rewrite -CapturedFU MidFU.
 have SavedFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in SavedFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in SavedFU.
 have IssueFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 2 by rewrite -SavedFU EXFU.
 have[RD[WEN FU]]:=reference_recorded_fields choices k.+1 s1 _ _ CurrentHistory after op owner issue Slot CurrentAt Active IssueFU.
 have EXRD:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXRD. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXRD.
 have RDWidth:size(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after))= 5 by rewrite(ReferenceMInstructionFields.ReferenceMInstructionFields.destination_field after op Active)size_extract.
 rewrite EXRD ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent RD(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ RDWidth)in WBTarget.
 have EXWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXWEN. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXWEN. rewrite WEN in EXWEN.
 change(Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::true])in EXWEN.
 have Effective:=MDURawWriteIntent.MDURawWriteIntent.mdu_raw_write_enabled ex_view EXFU EXWEN.
 have WBWrite:Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true]by rewrite WBEnable Effective.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices cycle.+1 s0 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ MidHistory)(ActualFlatEdgeView.ActualFlatEdgeView.view_state mid_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root mid_view).
 destruct Slots as[_[Valid _]]. rewrite WBSlot in Valid. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in Valid.
 have WBValid:Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true]by rewrite(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean mid_view)-Valid.
 have Qualified:=EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write mid_view.
 have Write:Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true]by rewrite Qualified WBValid WBWrite.
 have Data:=MDUResultWriteback.MDUResultWriteback.captured_result_to_wb choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous a0 t0 a1 s0 ex_view mid_view Capture EXFU.
 exists issue,cycle,previous,a0,t0,a1,slots,origin,ex_view,mid_view.
 split;first exact EvalMiddle. split;first exact SameBefore. split;first exact Cycle. split;first exact At. split;first exact Past. split;first exact PastAt. split;first exact EXSlot. split;first exact MidHistory. split;first exact WBSlot. split;first exact EXFU.
 split;first by rewrite SameStore. split;first by rewrite SameStore.
 by rewrite SameStore.
Qed.
Print Assumptions reference_recorded_fields.
Print Assumptions same_owner_selected_direct_before.
End MInstructionSelectedWritebackDirectBefore.
