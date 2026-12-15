From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseControlPacket CheckerBitwiseWritebackDestination ALURawWriteIntent EXWriteEnableHistory EXTokenHistoryValidity EffectiveWriteIntent EffectiveWriteIntentBindings.
From NutProof Require CheckerPastPhysicalWriteback CheckerPastWritebackViews CheckerBitwisePhysicalEffect ActualReferenceReset ReferenceBitwiseDestination.
From NutProof Require CheckerBitwiseCompletePacket CheckerBitwiseDataAgreement DUTOperandRegisterContract EXIssuePayloadHistory.
From NutProof Require CheckerPastWritebackDirectBefore WBIssueStoreOrigin RFPhaseBitwiseWritebackStep CheckerBitwiseDirectOperands.
From NutProof Require CheckerCStackImmediateCompletePacket CheckerRVCBitwiseJointWritebackViews CheckerRVCBitwiseWriteback ReferenceRVCBitwiseEffect RFPhaseRVCWritebackStep.
From NutProof Require ReferenceCADDI4SPNSourceFields RFPhaseCADDI4SPNWritebackLocalStep.
From NutProof Require CADDI4SPNActualResultAgreement CStackImmediateThreeViewRightOperand CheckerCStackImmediateDirectLeftOperand.
Module RFPhaseCADDI4SPNNormalLocalStep.

Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.




Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem normal_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(26257%num)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Evaluate Slot Active Reset Unit Previous.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have CurrentHistory:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Evaluate.
 have[issue_store[enqueue[source_store[At[Earlier[Capture[Instruction[RD[WEN[Function FU]]]]]]]]]]:=CheckerCStackImmediateCompletePacket.CheckerCStackImmediateCompletePacket.same_owner_destination choices k.+1 s1 _ _ CurrentHistory after owner CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN Slot Active.
 have[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[Past[EXSlot[Preserve[MidHistory[WBSlot[CurrentWB Data]]]]]]]]]]]]]]]]]]:=CheckerPastWritebackDirectBefore.CheckerPastWritebackDirectBefore.checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot.
 have[before_issue BeforeAt]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices k s0 tokens stores History owner CurrentWB.
 have[last[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have CurrentAt:EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some before_issue.
 { rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner BoundWB CurrentWB). exact BeforeAt. }
 change(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue_store)in At.
 rewrite At in CurrentAt. injection CurrentAt as Equal. subst before_issue.
 have PastAt:origin owner=Some issue_store by rewrite -Preserve.
 subst k.
 have SameStore:ActualRegisterLane.ActualRegisterLane.lane_store before=ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have EXRD:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXRD. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXRD.
 have CaptureActive:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have [FuCaptured[WBTarget WBEnable]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous a0 t0 a1 s0 ex_view mid_view CaptureActive.
 have FitRD:LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc 50659%num source_store)then CStackImmediateDestinationLookup.CStackImmediateDestinationLookup.destination CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after))else zeros 5)=
 (if is_zero(Store.acc 50659%num source_store)then CStackImmediateDestinationLookup.CStackImmediateDestinationLookup.destination CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after))else zeros 5).
 { case:(is_zero(Store.acc 50659%num source_store));apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width;[exact(CStackImmediateDestinationLookup.CStackImmediateDestinationLookup.destination_size _ _)|apply size_zeros]. }
 rewrite EXRD ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent RD FitRD in WBTarget.
 have ReferenceRD:=ReferenceCADDI4SPNSourceFields.ReferenceCADDI4SPNSourceFields.actual_destination after Active (proj1(CStackImmediateReferenceSelection.CStackImmediateReferenceSelection.active_instruction after CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN Active)).
 rewrite /CStackImmediateDestinationLookup.CStackImmediateDestinationLookup.destination -ReferenceRD in WBTarget.
 have EXWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXWEN,EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXWEN,EXFU.
 rewrite WEN CheckerBitwiseDestination.CheckerBitwiseDestination.fit_bit in EXWEN.
 rewrite FU CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.fit_fu in EXFU.
 have Normal:is_zero(Store.acc 50659%num source_store)=true.
 { rewrite EXFU CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.fit_fu in FuCaptured.
   rewrite -SameStore Unit in FuCaptured.
   destruct(is_zero(Store.acc 50659%num source_store));first reflexivity. discriminate FuCaptured. }
 have ActualALU:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 by rewrite EXFU Normal.
 have ActualRaw:Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::true] by rewrite EXWEN Normal.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices cycle.+1 s0 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ MidHistory)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root mid_view).
 destruct Slots as[_[Valid _]]. rewrite WBSlot in Valid. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in Valid.
 have WBValid:Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true] by rewrite(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean mid_view) -Valid.
 have Effective:=ALURawWriteIntent.ALURawWriteIntent.alu_raw_write_enabled ex_view ActualALU ActualRaw.
 have WBWrite:Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true] by rewrite WBEnable Effective.
 have Qualified:=EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write mid_view.
 have Write:Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true] by rewrite Qualified WBValid WBWrite.
 have[opissue[op_enqueue[op_source[OpAt[OpEarlier[OpCapture OpValue]]]]]]:=CheckerCStackImmediateDirectLeftOperand.CheckerCStackImmediateDirectLeftOperand.operands choices cycle.+1 older i0 s0 i1 s1 tokens stores events Ledger before after owner CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN Evaluate Slot Active Previous.
 change(EXFunctionHistory.EXFunctionHistory.record_issue cycle.+1(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some opissue)in OpAt.
 rewrite At in OpAt. injection OpAt as OpEqual. subst opissue.
 have IssueWrite:Store.acc 8333%num issue_store=[::true] by rewrite WEN Normal.
 have LeftMatch:=OpValue IssueWrite.
 have ActualData:Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(26325%num)(ActualRegisterLane.ActualRegisterLane.lane_store after)).
 {
   have ActualFunction:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle t0 slots origin Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view) owner EXSlot.
   rewrite PastAt in ActualFunction. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in ActualFunction.
   rewrite Function Normal CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat in ActualFunction.
   have Selected:Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 7 64 by rewrite ActualFunction.
   have ActualRight:=CStackImmediateThreeViewRightOperand.CStackImmediateThreeViewRightOperand.actual_three_view_operands choices cycle t0 slots origin previous a0 a1 s0 i1 s1 ex_view mid_view after owner CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN Past EvalMiddle Evaluate EXSlot Selected Active.
   have Payload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices cycle t0 slots origin Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view).
   have Left:=Payload 2 (erefl true) owner EXSlot. rewrite PastAt in Left.
   cbn[EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width EXFunctionHistory.EXFunctionHistory.field_value]in Left.
   have ALULeft:=DUTOperandRegisterContract.dut_left_operand_register _ _ _ _ _ ex_view.
   rewrite Left ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in ALULeft.
   have RefRead:=ReferenceCADDI4SPNSourceFields.ReferenceCADDI4SPNSourceFields.stack_read after.
   have Width:size(Store.acc 14779%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=64 by rewrite RefRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have ActualLeft:Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=Store.acc 14779%num(ActualRegisterLane.ActualRegisterLane.lane_store after).
   { rewrite ALULeft LeftMatch. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width). }
   have Agree:=CADDI4SPNActualResultAgreement.CADDI4SPNActualResultAgreement.actual_result choices cycle t0 slots origin Past previous a0 ex_view _ _ _ _ after Selected ActualLeft ActualRight.

   have FUZero:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 by rewrite EXFU Normal.
   rewrite(Data FUZero). exact Agree.
 }
 have ActualWrite:Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] by rewrite SameStore Write.
 have ActualRD:Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=Store.acc(26326%num)(ActualRegisterLane.ActualRegisterLane.lane_store after) by rewrite SameStore WBTarget Normal.
 exact(RFPhaseCADDI4SPNWritebackLocalStep.RFPhaseCADDI4SPNWritebackLocalStep.add_step choices cycle.+1 older i0 s0 i1 s1 tokens stores events before after owner Ledger Evaluate Slot Active Reset Previous ActualWrite ActualRD ActualData).
Qed.
End RFPhaseCADDI4SPNNormalLocalStep.
