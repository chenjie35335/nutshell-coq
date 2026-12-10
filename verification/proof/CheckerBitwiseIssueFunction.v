From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceDUTBitwiseFunction EXFunctionFUInputOrigin DUTQueueNoSecondCapture DUTDecoderLSUNonAtomic DUTQueueFunctionDecoderRoute DUTQueueFUDecoderRoute.
Module CheckerBitwiseIssueFunction.
Lemma fit_nat width value : LoCircuit.LoCircuit.fit(Fuint width)(from_nat width value)=from_nat width value.
Proof.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Keep:=low_size(from_nat width value). rewrite size_from_nat in Keep. exact Keep.
Qed.
Theorem recorded_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue_store :
 stores owner=Some issue_store ->
 exists enqueue source_store,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(8378%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(3388%num)source_store) /\
 Store.acc(8336%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc(3346%num)source_store) /\
 Store.acc(8337%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(3347%num)source_store).
Proof.
 intro At.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have [older [inputs [past [pastorigins [view [Past [Same Capture]]]]]]]:=Witness owner issue_store At.
 have [position [Bound [Index [Word [Function InputFU]]]]]:=
 DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices owner older inputs past pastorigins view Past.
 have [enqueue [second [source_store [Source [Earlier Event]]]]]:=
 DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices owner older inputs past pastorigins view Past ltac:(by rewrite -Same).
 have Tail:to_nat(Store.acc(312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=position.
 { rewrite Index. exact(@to_nat_from_nat_bounded 2 position Bound). }
 rewrite Tail in Source. rewrite Source in Word Function InputFU.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Event. subst second.
 exists enqueue,source_store. split;first exact Earlier. split;first exact Event.
 rewrite Same Word Function InputFU.
 cbn [DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value
 DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width
 DUTQueuePacketWrite.DUTQueuePacketWrite.input0_field DUTQueuePacketWrite.DUTQueuePacketWrite.input1_field
 DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value DUTQueueFUOrigin.DUTQueueFUOrigin.field_value].
 repeat split;reflexivity.
Qed.
Theorem same_owner_issue_function choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc(8336%num)issue_store=(if is_zero(Store.acc(50659%num)source_store) then from_nat 7(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.code f) else from_nat 7 0) /\
 Store.acc(8337%num)issue_store=(if is_zero(Store.acc(50659%num)source_store) then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Slot Ordinary Active.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue [source_store [Earlier [Capture [Word [Function FU]]]]]]:=recorded_fields choices k states tokens stores History owner issue_store At.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_ [_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite (Projection owner) At in Instruction.
 cbn [EXFunctionHistory.EXFunctionHistory.field_value] in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 have Saved:=Capture.
 destruct Capture as [o [i [s [origins [source_view [Prefix [Same Captured]]]]]]]. subst source_store.
 change(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have Pattern:=ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.reference_pattern view f Ordinary Active.
 rewrite Instruction (ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low source_view)in Pattern.
 have [DecodedFunction DecodedFU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.complete_fields source_view f Ordinary Pattern.
 rewrite (DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function source_view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.function_port_source source_view false)
 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent DecodedFunction in Function.
 rewrite (DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function source_view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source source_view false)
 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent DecodedFU in FU.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view).
 split;first exact At. split;first exact Earlier. split;first exact Saved. split;first exact Instruction.
 destruct(is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))in Function,FU|-*;
 rewrite fit_nat in Function,FU;
 exact(conj Function FU).
Qed.
Print Assumptions recorded_fields.
Print Assumptions same_owner_issue_function.
End CheckerBitwiseIssueFunction.
