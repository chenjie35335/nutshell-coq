From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseControlPacket CheckerBitwiseWritebackDestination ALURawWriteIntent EXWriteEnableHistory EXTokenHistoryValidity EffectiveWriteIntent EffectiveWriteIntentBindings.
From NutProof Require CheckerPastPhysicalWriteback CheckerPastWritebackViews CheckerBitwisePhysicalEffect ActualReferenceReset ReferenceBitwiseDestination.
From NutProof Require CheckerBitwiseCompletePacket CheckerBitwiseDataAgreement DUTOperandRegisterContract EXIssuePayloadHistory.
From NutProof Require CheckerPastWritebackDirectBefore WBIssueStoreOrigin RFPhaseBitwiseWritebackStep CheckerBitwiseDirectOperands.
From NutProof Require CheckerCRegisterAddCompletePacket CheckerRVCBitwiseJointWritebackViews CheckerRVCBitwiseWriteback CheckerCRegisterAddDirectOperands ReferenceRVCBitwiseEffect RFPhaseRVCWritebackStep.
From NutProof Require CSUBActualResultAgreement CRegisterAddReferenceReads RFPhaseCRegisterAddWritebackLocalStep.
From NutProof Require CMVActualResultAgreement CADDActualResultAgreement CRegisterAddReferenceZeroAlias.
Module RFPhaseCRegisterAddNormalLocalStep.



Definition left op:VarOrder.T:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>22466%num|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>23898%num end.
Definition right op:VarOrder.T:=match op with NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CMV=>9764%num|NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.CADD=>22466%num end.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.




Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem normal_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Evaluate Slot Active Reset Unit Previous.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have CurrentHistory:=NutProof.EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores before after History Evaluate.
 have[issue_store[enqueue[source_store[At[Earlier[Capture[Instruction[RD[WEN[Function FU]]]]]]]]]]:=CheckerCRegisterAddCompletePacket.CheckerCRegisterAddCompletePacket.same_owner_destination choices k.+1 s1 _ _ CurrentHistory after owner op Slot Active.
 have[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[Past[EXSlot[Preserve[MidHistory[WBSlot[CurrentWB Data]]]]]]]]]]]]]]]]]]:=CheckerPastWritebackDirectBefore.CheckerPastWritebackDirectBefore.checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot.
 have[before_issue BeforeAt]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices k s0 tokens stores History owner CurrentWB.
 have[last[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have CurrentAt:NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some before_issue.
 { rewrite(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner BoundWB CurrentWB). exact BeforeAt. }
 change(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue_store)in At.
 rewrite At in CurrentAt. injection CurrentAt as Equal. subst before_issue.
 have PastAt:origin owner=Some issue_store by rewrite -Preserve.
 subst k.
 have SameStore:NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold NutProof.ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have EXRD:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXRD. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXRD.
 have CaptureActive:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have [FuCaptured[WBTarget WBEnable]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous a0 t0 a1 s0 ex_view mid_view CaptureActive.
 have FitRD:LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc 50659%num source_store)then extract 11 7(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))else zeros 5)=
 (if is_zero(Store.acc 50659%num source_store)then extract 11 7(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))else zeros 5).
 { case:(is_zero(Store.acc 50659%num source_store));apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width;[apply size_extract|apply size_zeros]. }
 rewrite EXRD ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent RD FitRD in WBTarget.
 have ReferenceRD:=CRegisterAddReferenceReads.CRegisterAddReferenceReads.actual_destination after op Active.
 rewrite -ReferenceRD in WBTarget.
 have EXWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle t0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXWEN,EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXWEN,EXFU.
 rewrite WEN CheckerBitwiseDestination.CheckerBitwiseDestination.fit_bit in EXWEN.
 rewrite FU CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.fit_fu in EXFU.
 have Normal:is_zero(Store.acc 50659%num source_store)=true.
 { rewrite EXFU CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.fit_fu in FuCaptured.
   rewrite -SameStore Unit in FuCaptured.
   destruct(is_zero(Store.acc 50659%num source_store));first reflexivity. discriminate FuCaptured. }
 have ActualALU:Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 by rewrite EXFU Normal.
 have ActualRaw:Store.acc 7963%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::true] by rewrite EXWEN Normal.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices cycle.+1 s0 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ MidHistory)_(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root mid_view).
 destruct Slots as[_[Valid _]]. rewrite WBSlot in Valid. cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in Valid.
 have WBValid:Store.acc 7921%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true] by rewrite(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean mid_view) -Valid.
 have Effective:=ALURawWriteIntent.ALURawWriteIntent.alu_raw_write_enabled ex_view ActualALU ActualRaw.
 have WBWrite:Store.acc 7875%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true] by rewrite WBEnable Effective.
 have Qualified:=EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write mid_view.
 have Write:Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid_view)=[::true] by rewrite Qualified WBValid WBWrite.
 have[opissue[op_enqueue[op_source[OpAt[OpEarlier[OpCapture OpValues]]]]]]:=CheckerCRegisterAddDirectOperands.CheckerCRegisterAddDirectOperands.operands choices cycle.+1 older i0 s0 i1 s1 tokens stores events Ledger before after owner op Evaluate Slot Active Previous.
 change(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue cycle.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some opissue)in OpAt.
 rewrite At in OpAt. injection OpAt as OpEqual. subst opissue.
 have IssueWrite:Store.acc 8333%num issue_store=[::true] by rewrite WEN Normal.
 have Match:=OpValues IssueWrite.
 have ActualData:Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.ReferenceCRegisterAddRowEffect.ReferenceCRegisterAddRowEffect.data op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
 {
   have ActualFunction:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle t0 slots origin Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view) owner EXSlot.
   rewrite PastAt in ActualFunction. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in ActualFunction.
   rewrite Function Normal CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat in ActualFunction.
   have Payload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices cycle t0 slots origin Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view).
   have Left:=Payload 2 (erefl true) owner EXSlot. have Right:=Payload 3 (erefl true) owner EXSlot.
   rewrite PastAt in Left Right.
   cbn[EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width EXFunctionHistory.EXFunctionHistory.field_value]in Left,Right.
   have ALULeft:=DUTOperandRegisterContract.dut_left_operand_register _ _ _ _ _ ex_view.
   have ALURight:=DUTOperandRegisterContract.dut_right_operand_register _ _ _ _ _ ex_view.
   rewrite Left ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in ALULeft.
   rewrite Right ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in ALURight.
   have Selected:Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 7 64 by rewrite ActualFunction.
   have[LeftMatch RightMatch]:=Match.
   have[LRead RRead]:=CRegisterAddReferenceReads.CRegisterAddReferenceReads.actual_reads after.
   have ZeroAlias:=CRegisterAddReferenceZeroAlias.CRegisterAddReferenceZeroAlias.actual_value after.
   have LeftWidth:size(Store.acc(left op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=64.
   { destruct op;[rewrite /left RRead|rewrite /left LRead];by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
   have RightWidth:size(Store.acc(right op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=64.
   { destruct op;[rewrite /right ZeroAlias|rewrite /right RRead];by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
   have ActualLeft:Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=Store.acc(left op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
   { rewrite ALULeft LeftMatch. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ LeftWidth). }
   have ActualRight:Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=Store.acc(right op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
   { rewrite ALURight RightMatch. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ RightWidth). }
   have Agree:LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex_view))=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.ReferenceCRegisterAddRowEffect.ReferenceCRegisterAddRowEffect.data op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
   { destruct op.
     - exact(CMVActualResultAgreement.CMVActualResultAgreement.actual_result choices cycle t0 slots origin Past previous a0 ex_view _ _ _ _ after Selected ActualLeft ActualRight).
     - exact(CADDActualResultAgreement.CADDActualResultAgreement.actual_result choices cycle t0 slots origin Past previous a0 ex_view _ _ _ _ after Selected ActualLeft ActualRight).
   }
   have FUZero:Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 by rewrite EXFU Normal.
   rewrite(Data FUZero). exact Agree.
 }
 have ActualWrite:Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] by rewrite SameStore Write.
 have ActualRD:Store.acc 8027%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=Store.acc(15936%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) by rewrite SameStore WBTarget Normal.
 exact(RFPhaseCRegisterAddWritebackLocalStep.RFPhaseCRegisterAddWritebackLocalStep.add_step choices cycle.+1 older i0 s0 i1 s1 tokens stores events before after owner op Ledger Evaluate Slot Active Reset Previous ActualWrite ActualRD ActualData).
Qed.
End RFPhaseCRegisterAddNormalLocalStep.
