From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseControlPacket CheckerBitwiseWritebackDestination ALURawWriteIntent EXWriteEnableHistory EXTokenHistoryValidity EffectiveWriteIntent EffectiveWriteIntentBindings.
From NutProof Require CheckerPastPhysicalWriteback CheckerPastWritebackViews CheckerBitwisePhysicalEffect ActualReferenceReset ReferenceBitwiseDestination.
From NutProof Require CheckerBitwiseCompletePacket CheckerBitwiseDataAgreement DUTOperandRegisterContract EXIssuePayloadHistory.
From NutProof Require CheckerRVCBitwiseCompletePacket CheckerRVCBitwiseWriteback ReferenceRVCBitwiseEffect.
From NutProof Require ReferenceCAndiInstruction ReferenceCAndiEffect ReferenceCAndiSources CheckerCAndiReadAgreement.
Module CheckerCAndiJointWritebackViews.
Definition operation (_:unit):=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.AndOp.
Definition operands_match (_:unit) issue reference:=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 25905%num reference) /\
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)=Store.acc 23896%num reference.
Lemma operation_tag f : DUTCAndiControl.DUTCAndiControl.code f=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.tag(operation f).
Proof. destruct f;reflexivity. Qed.
Lemma expression_agreement f issue reference :
 DUTCAndiControl.DUTCAndiControl.supported f=true -> operands_match f issue reference ->
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.calculate(operation f)(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue))(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)))=ReferenceCAndiEffect.ReferenceCAndiEffect.expression reference.
Proof. move=>_[Left Right]. rewrite Left Right. reflexivity. Qed.
Lemma actual_destination {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(f:unit):
 DUTCAndiControl.DUTCAndiControl.supported f=true -> is_zero(Store.acc 25830%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(ReferenceCAndiEffect.ReferenceCAndiEffect.destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
Proof. intros _ Active. rewrite(CheckerCAndiReadAgreement.CheckerCAndiReadAgreement.prime_index _ 9 7 (erefl _)). exact(proj2(ReferenceCAndiSources.ReferenceCAndiSources.actual_read_and_destination view Active)). Qed.
Lemma fit_destination b word : LoCircuit.LoCircuit.fit(Fuint 5)(if b then DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index word 9 7 else zeros 5)=if b then DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index word 9 7 else zeros 5.
Proof. destruct b;last reflexivity. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime. by rewrite size_cat size_from_nat. Qed.
Theorem same_owner_joint_writeback_views choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 DUTCAndiControl.DUTCAndiControl.supported f=true ->
 is_zero(Store.acc(25830%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store cycle older i0 s0 i1 s1 slots origin
 (ex_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (wb_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1) after_inputs
 (after_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)s1 after_inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)1[::NutCoreModel.lo_module_0]0%num[::]s1 after_inputs false=Some states /\
 ActualFlatEdgeView.ActualFlatEdgeView.view_state view=ActualFlatEdgeView.ActualFlatEdgeView.view_state after_view /\
 stores owner=Some issue_store /\ Store.acc 8333%num issue_store=[::is_zero(Store.acc 50659%num source_store)] /\ enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 k=cycle.+2 /\ EXFunctionHistory.EXFunctionHistory.origin_history choices cycle s0 slots origin /\ origin owner=Some issue_store /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)(EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)origin) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)slots)=Some owner /\
 Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=(if is_zero(Store.acc 50659%num source_store)then Store.acc (ReferenceCAndiEffect.ReferenceCAndiEffect.destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view)else zeros 5) /\
 Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::is_zero(Store.acc 50659%num source_store)] /\
 (is_zero(Store.acc 50659%num source_store)=true ->
 operands_match f issue_store(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=ReferenceCAndiEffect.ReferenceCAndiEffect.expression(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 1297%num (ActualRegisterLane.ActualRegisterLane.lane_store wb_view))then
 if is_zero(Store.acc 50659%num source_store)then
 if Store.acc (ReferenceCAndiEffect.ReferenceCAndiEffect.destination f) (ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)then
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view))else
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store wb_view))else
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store wb_view))else from_nat 64 0.
Proof.
 move=> Slot Ordinary Active. destruct f.
 have [issue_store[enqueue[source_store[At[Earlier[Capture[Instruction[RD[WEN[Function FU]]]]]]]]]]:=ReferenceCAndiInstruction.ReferenceCAndiInstruction.same_owner_destination choices k states tokens stores History view owner Slot Active.
 have [cycle[older[i0[s0[i1[s1[slots[origin[ex_view[wb_view[after_inputs[after_view[EvaluateAfter[SameAfter[Cycle[Past[EXSlot[Preserve[WBHistory[WBSlot[BankCarry Data]]]]]]]]]]]]]]]]]]]]]:=CheckerPastWritebackViews.CheckerPastWritebackViews.checker_writeback_views choices k states tokens stores History phase previous inputs view owner Slot.
 have PastAt:origin owner=Some issue_store by rewrite -Preserve.
 have EXRD:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination choices cycle s0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXRD. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXRD.
 have CaptureActive:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have [_[WBTarget WBEnable]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 ex_view wb_view CaptureActive.
 rewrite EXRD ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent RD fit_destination in WBTarget.
 have ReferenceRD:=actual_destination view tt Ordinary Active.
 rewrite -ReferenceRD in WBTarget.
 have EXWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices cycle s0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle s0 slots origin Past(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view)owner EXSlot.
 rewrite PastAt in EXWEN,EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXWEN,EXFU.
 rewrite WEN CheckerBitwiseDestination.CheckerBitwiseDestination.fit_bit in EXWEN.
 rewrite FU CheckerBitwiseControlPacket.CheckerBitwiseControlPacket.fit_fu in EXFU.
 have Slots:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices cycle.+1 s1 _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ WBHistory)(ActualFlatEdgeView.ActualFlatEdgeView.view_state wb_view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root wb_view).
 destruct Slots as[_[Valid _]]. rewrite WBSlot in Valid. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied]in Valid.
 have WBValid:Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::true] by rewrite(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean wb_view) -Valid.
 have Write:Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::is_zero(Store.acc 50659%num source_store)].
 { have Qualified:=EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write wb_view. rewrite WBValid in Qualified.
   case Clear:(is_zero(Store.acc 50659%num source_store)).
   - have Raw:Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::true] by rewrite EXWEN Clear.
     have ALU:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 by rewrite EXFU Clear.
     have Effective:=ALURawWriteIntent.ALURawWriteIntent.alu_raw_write_enabled ex_view ALU Raw.
     have WBWrite:Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::true] by rewrite WBEnable Effective.
     by rewrite Qualified WBWrite.
   - have Raw:Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::false] by rewrite EXWEN Clear.
     have[bit Effective]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit ex_view 41698%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41785%num)(@Eref VarOrder.T 41784%num))ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto)ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.target_type;cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.targets List.In];tauto).
     have Suppressed:Store.acc 41698%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=[::false].
     { destruct bit;last exact Effective.
       have Impossible:=EffectiveWriteIntent.EffectiveWriteIntent.ex_effective_implies_raw ex_view Effective. rewrite Raw in Impossible. discriminate Impossible. }
     have WBWrite:Store.acc 7875%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=[::false] by rewrite WBEnable Suppressed.
     by rewrite Qualified WBWrite. }
 have WBData:is_zero(Store.acc 50659%num source_store)=true ->
 operands_match tt issue_store(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 8025%num(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=ReferenceCAndiEffect.ReferenceCAndiEffect.expression(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { move=>Normal Match.
   have ActualFunction:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle s0 slots origin Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view) owner EXSlot.
   rewrite PastAt in ActualFunction. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in ActualFunction.
   rewrite Function Normal CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat in ActualFunction.
   have Payload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices cycle s0 slots origin Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view).
   have Left:=Payload 2 (erefl true) owner EXSlot. have Right:=Payload 3 (erefl true) owner EXSlot.
   rewrite PastAt in Left Right.
   cbn[EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width EXFunctionHistory.EXFunctionHistory.field_value]in Left,Right.
   have ALULeft:=DUTOperandRegisterContract.dut_left_operand_register _ _ _ _ _ ex_view.
   have ALURight:=DUTOperandRegisterContract.dut_right_operand_register _ _ _ _ _ ex_view.
   rewrite Left ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in ALULeft.
   rewrite Right ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in ALURight.
   have Selected:Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 7(DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.tag(operation tt)).
   { by rewrite ActualFunction (operation_tag tt). }
   have Output:=DUTALUBitwise64LocalOutput.DUTALUBitwise64LocalOutput.selected_output ex_view(operation tt)Selected.
   have FUZero:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 by rewrite EXFU Normal.
   rewrite(Data FUZero)Output ALULeft ALURight ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
   exact(expression_agreement tt _ _ Ordinary Match). }
 exists issue_store,enqueue,source_store,cycle,older,i0,s0,i1,s1,slots,origin,ex_view,wb_view,after_inputs,after_view.
 apply(conj EvaluateAfter). apply(conj SameAfter).
 apply(conj At). apply(conj WEN). apply(conj Earlier). apply(conj Capture). apply(conj Cycle). apply(conj Past). apply(conj PastAt). apply(conj WBHistory). apply(conj WBSlot). apply(conj WBTarget). apply(conj Write). apply(conj WBData).
 move=>p Member. rewrite(BankCarry p Member)(RFPendingEffect.RFPendingEffect.actual_next p wb_view Member).
 have [Reset[Enable[Destination DataField]]]:=CheckerBitwisePhysicalEffect.CheckerBitwisePhysicalEffect.controls p Member.
 unfold RFPendingEffect.RFPendingEffect.next_value.
 rewrite Reset Enable Destination DataField WBTarget Write (ActualReferenceReset.ActualReferenceReset.physical_reset_equal wb_view).
 case Clear:(is_zero(Store.acc 50659%num source_store));reflexivity.
Qed.
Print Assumptions same_owner_joint_writeback_views.
End CheckerCAndiJointWritebackViews.
