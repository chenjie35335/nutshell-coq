From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require JALRRecordedWritebackFields CheckerPastWritebackDirectBefore WBIssueStoreOrigin ADDRecordedWritebackFields CheckerIssueStoreOrigin CheckerBitwiseControlPacket CheckerBitwiseWritebackDestination ALURawWriteIntent EXWriteEnableHistory EXTokenHistoryValidity EffectiveWriteIntent EffectiveWriteIntentBindings.
Module JALRSelectedWritebackDirectBefore.
Theorem same_owner_selected_jump_direct_before choices k older i0 s0 i1 s1 tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc 32893%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 exists issue_store cycle previous a0 t0 a1 slots origin
 (ex_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)previous a0 t0)
 (mid_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)t0 a1 s0),
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]t0 a1 false=Some s0 /\
 ActualFlatEdgeView.ActualFlatEdgeView.view_state before=ActualFlatEdgeView.ActualFlatEdgeView.view_state mid_view /\k=cycle.+1 /\
 stores owner=Some issue_store /\EXFunctionHistory.EXFunctionHistory.origin_history choices cycle t0 slots origin /\origin owner=Some issue_store /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token slots=Some owner /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 s0(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)(EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)origin) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)=Some owner /\
 (True ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 /\
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) /\
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] /\
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view))).
Proof.
 move=>EvaluateAfter Slot Active Unit.
 have[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[Past[EXSlot[Preserve[MidHistory[WBSlot[CurrentWB Data]]]]]]]]]]]]]]]]]]:=CheckerPastWritebackDirectBefore.CheckerPastWritebackDirectBefore.checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner EvaluateAfter Slot.
 have[issue_store At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices k s0 tokens stores History owner CurrentWB.
 have PastAt:origin owner=Some issue_store by rewrite -Preserve.
 have CurrentHistory:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History EvaluateAfter.
 have[last[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have CurrentAt:EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue_store.
 { rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner BoundWB CurrentWB). exact At. }
 exists issue_store,cycle,previous,a0,t0,a1,slots,origin,ex_view,mid_view.
 split;first exact EvalMiddle. split;first exact SameBefore. split;first exact Cycle. split;first exact At. split;first exact Past. split;first exact PastAt. split;first exact EXSlot. split;first exact MidHistory. split;first exact WBSlot.
 move=>Unused.
 have CaptureActive:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have[FuCaptured[WBTarget WBEnable]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous a0 t0 a1 s0 ex_view mid_view CaptureActive.
 have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store before=ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have PacketFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle t0 slots origin Past _(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in PacketFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in PacketFU.
 have Captured:Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue_store).
 { by rewrite SameStore FuCaptured PacketFU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have Selected:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue_store)=from_nat 3 0 by rewrite -Captured Unit.
 have[RD[WEN FU]]:=JALRRecordedWritebackFields.JALRRecordedWritebackFields.same_owner_selected_fields choices k.+1 s1 _ _ CurrentHistory after owner issue_store Slot CurrentAt Active Selected.
 have EXRD:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXRD. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXRD.
 rewrite EXRD ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent RD (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 _)) in WBTarget.
 have EXWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXWEN,EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXWEN,EXFU.
 rewrite WEN in EXWEN.
 rewrite FU in EXFU. change(Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0)in EXFU. change(Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::true])in EXWEN.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices cycle.+1 s0 _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ MidHistory)(ActualFlatEdgeView.ActualFlatEdgeView.view_state mid_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root mid_view).
 destruct Slots as[_[Valid _]]. rewrite WBSlot in Valid. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in Valid.
 have WBValid:Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true] by rewrite(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean mid_view) -Valid.
 have Effective:=ALURawWriteIntent.ALURawWriteIntent.alu_raw_write_enabled ex_view EXFU EXWEN.
 have WBWrite:Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true] by rewrite WBEnable Effective.
 have Qualified:=EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write mid_view.
 have Write:Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true] by rewrite Qualified WBValid WBWrite.
 have BeforeTarget:Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)).
 { change(Store.acc 8027%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after))). rewrite SameBefore. exact WBTarget. }
 have BeforeWrite:Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true].
 { change(Store.acc 8029%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=[::true]). rewrite SameBefore. exact Write. }
 exact(conj EXFU(conj BeforeTarget(conj BeforeWrite(Data EXFU)))).
Qed.
Print Assumptions same_owner_selected_jump_direct_before.
End JALRSelectedWritebackDirectBefore.
