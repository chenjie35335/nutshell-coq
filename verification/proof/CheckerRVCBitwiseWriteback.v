From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CheckerBitwiseIssueFunction CheckerBitwisePastEX CheckerPastALUWriteback RFPendingEffect ReferenceDUTRVCBitwiseFunction ReferenceDUTBitwiseFunction EXFunctionFUInputOrigin DUTQueueNoSecondCapture DUTDecoderLSUNonAtomic DUTQueueFunctionDecoderRoute DUTQueueFUDecoderRoute.
Module CheckerRVCBitwiseWriteback.
Theorem same_owner_issue_function choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc(8336%num)issue_store=(if is_zero(Store.acc(50659%num)source_store) then from_nat 7(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.code f) else from_nat 7 0) /\
 Store.acc(8337%num)issue_store=(if is_zero(Store.acc(50659%num)source_store) then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Slot Ordinary Active.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue [source_store [Earlier [Capture [Word [Function FU]]]]]]:=CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.recorded_fields choices k states tokens stores History owner issue_store At.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_ [_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite (Projection owner) At in Instruction.
 cbn [EXFunctionHistory.EXFunctionHistory.field_value] in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 have Saved:=Capture.
 destruct Capture as [o [i [s [origins [source_view [Prefix [Same Captured]]]]]]]. subst source_store.
 change(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have Pattern:=ReferenceDUTRVCBitwiseFunction.ReferenceDUTRVCBitwiseFunction.reference_pattern view f Ordinary Active.
 rewrite Instruction (ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low source_view)in Pattern.
 have [DecodedFunction DecodedFU]:=DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.complete_fields source_view f Ordinary Pattern.
 rewrite (DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function source_view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.function_port_source source_view false)
 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent DecodedFunction in Function.
 rewrite (DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function source_view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source source_view false)
 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent DecodedFU in FU.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view).
 split;first exact At. split;first exact Earlier. split;first exact Saved. split;first exact Instruction.
 destruct(is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))in Function,FU|-*;
 rewrite CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat in Function,FU;
 exact(conj Function FU).
Qed.
Definition operation f := match f with
 ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F7=>DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.OrOp
 | ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F8=>DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.AndOp
 | _=>DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.XorOp end.
Lemma operation_tag f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.code f=DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.tag(operation f).
Proof. destruct f;cbn;intros;try discriminate;reflexivity. Qed.
Theorem same_owner_writeback choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store cycle older ex_inputs ex_states wb_inputs wb_states ex_tokens ex_stores
 (ex_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older ex_inputs ex_states)
 (wb_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)ex_states wb_inputs wb_states),
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 k=cycle.+2 /\ EXFunctionHistory.EXFunctionHistory.origin_history choices cycle ex_states ex_tokens ex_stores /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ex_tokens=Some owner /\ ex_stores owner=Some issue_store /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 wb_states
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)ex_tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)ex_stores) /\
 RFPendingEffect.RFPendingEffect.physical_contract (RFPendingEffect.RFPendingEffect.actual_effect wb_view cycle.+1 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)ex_tokens)) /\
 RFPendingEffect.RFPendingEffect.effect_wb_token (RFPendingEffect.RFPendingEffect.actual_effect wb_view cycle.+1 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)ex_tokens))=Some owner /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc(41619%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8326%num)issue_store) /\
 Store.acc(41618%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8325%num)issue_store) /\
 Store.acc(41617%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=
 (if is_zero(Store.acc(50659%num)source_store) then from_nat 7(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.code f) else from_nat 7 0) /\
 Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=
 (if is_zero(Store.acc(50659%num)source_store) then from_nat 3 0 else from_nat 3 3) /\
 (is_zero(Store.acc(50659%num)source_store)=true ->
 Store.acc(8025%num)(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.calculate(operation f)
 (LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8326%num)issue_store))
 (LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8325%num)issue_store)))).
Proof.
 intros Slot Ordinary Active.
 have [issue_store [enqueue [source_store [At [Earlier [Capture [Instruction [Function FU]]]]]]]]:=
 same_owner_issue_function choices k states tokens stores History view owner f Slot Ordinary Active.
 have [cycle [older [ex_inputs [ex_states [wb_inputs [wb_states [ex_tokens [ex_stores [ex_view [wb_view [Cycle [Past [EXSlot [Preserve [WBHistory [WBSlot Carry]]]]]]]]]]]]]]]]:=
 CheckerPastALUWriteback.CheckerPastALUWriteback.checker_alu_writeback choices k states tokens stores History owner Slot.
 have PastAt:ex_stores owner=Some issue_store by rewrite -Preserve.
 have ActualFunction:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_function_correspondence choices cycle ex_states ex_tokens ex_stores Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view) owner EXSlot.
 have ActualFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu choices cycle ex_states ex_tokens ex_stores Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view) owner EXSlot.
 have Payload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices cycle ex_states ex_tokens ex_stores Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root ex_view).
 have Left:=Payload 2 (erefl true) owner EXSlot. have Right:=Payload 3 (erefl true) owner EXSlot.
 rewrite PastAt in Left Right.
 cbn[EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width EXFunctionHistory.EXFunctionHistory.field_value]in Left,Right.
 have ALULeft:=DUTOperandRegisterContract.dut_left_operand_register _ _ _ _ _ ex_view.
 have ALURight:=DUTOperandRegisterContract.dut_right_operand_register _ _ _ _ _ ex_view.
 rewrite Left ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in ALULeft.
 rewrite Right ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in ALURight.
 rewrite PastAt in ActualFunction ActualFU.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in ActualFunction,ActualFU.
 rewrite Function in ActualFunction. rewrite FU in ActualFU.
 have FinalFunction:Store.acc(41617%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=(if is_zero(Store.acc(50659%num)source_store)then from_nat 7(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.code f)else from_nat 7 0).
 { destruct(is_zero(Store.acc(50659%num)source_store))in ActualFunction|-*;rewrite CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat in ActualFunction;exact ActualFunction. }
 have FinalFU:Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=(if is_zero(Store.acc(50659%num)source_store)then from_nat 3 0 else from_nat 3 3).
 { destruct(is_zero(Store.acc(50659%num)source_store))in ActualFU|-*;rewrite CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat in ActualFU;exact ActualFU. }
 exists issue_store,enqueue,source_store,cycle,older,ex_inputs,ex_states,wb_inputs,wb_states,ex_tokens,ex_stores,ex_view,wb_view.
 split;first exact At. split;first exact Earlier. split;first exact Capture.
 split;first exact Cycle. split;first exact Past. split;first exact EXSlot. split;first exact PastAt.
 split;first exact WBHistory.
 split;first exact(RFPendingEffect.RFPendingEffect.actual_effect_contract wb_view cycle.+1 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)ex_tokens)).
 split;first exact WBSlot.
 split;first exact Instruction. split;first exact ALULeft. split;first exact ALURight. split;first exact FinalFunction. split;first exact FinalFU.
 intro Normal.
 have Selected:Store.acc(41617%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 7(DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.tag(operation f)).
 { rewrite FinalFunction Normal (operation_tag f Ordinary). reflexivity. }
 have Output:=DUTALUBitwise64LocalOutput.DUTALUBitwise64LocalOutput.selected_output ex_view(operation f)Selected.
 rewrite ALULeft ALURight in Output.
 have FUZero:Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 0 by rewrite FinalFU Normal.
 rewrite (Carry FUZero) Output ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
Qed.
Print Assumptions same_owner_writeback.
End CheckerRVCBitwiseWriteback.
