From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CheckerBitwiseDestination CheckerBitwiseIssueFunction DUTQueueControlOriginIssue DUTQueueControlCaptureInput DUTBitwiseDestinationIndex DUTBitwiseDestinationPorts.
Module CheckerBitwiseCompletePacket.
Lemma fit_fu b :LoCircuit.LoCircuit.fit(Fuint 3)(if b then from_nat 3 0 else from_nat 3 3)=if b then from_nat 3 0 else from_nat 3 3.
Proof. destruct b;apply CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat. Qed.
Theorem recorded_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue_store :
 stores owner=Some issue_store ->
 exists enqueue source_store,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(8378%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(3388%num)source_store) /\
 Store.acc(8332%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc(3342%num)source_store) /\
 Store.acc(8333%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(3343%num)source_store) /\
 Store.acc(8336%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc(3346%num)source_store) /\
 Store.acc(8337%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(3347%num)source_store).
Proof.
 intro At.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have [older [inputs [past [pastorigins [view [Past [Same Capture]]]]]]]:=Witness owner issue_store At.
 have [position [Bound [Index [Word [Function InputFU]]]]]:=
 DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices owner older inputs past pastorigins view Past.
 have [enqueue [second [source_store [Source [Earlier [Event Control]]]]]]:=
 DUTQueueControlOriginIssue.DUTQueueControlOriginIssue.issue_control_capture choices owner older inputs past pastorigins view Past ltac:(by rewrite -Same).
 have Tail:to_nat(Store.acc(312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=position.
 { rewrite Index. exact(@to_nat_from_nat_bounded 2 position Bound). }
 rewrite Tail in Source. rewrite Source in Word Function InputFU.
 have ControlRD:=Control 0 (erefl true).
 have ControlWEN:=Control 1 (erefl true).
 have InputRD:=DUTQueueControlCaptureInput.DUTQueueControlCaptureInput.actual_capture_input view 0 ltac:(cbn[DUTQueueControlSelectionBindings.DUTQueueControlSelectionBindings.fields iota List.In];tauto).
 have InputWEN:=DUTQueueControlCaptureInput.DUTQueueControlCaptureInput.actual_capture_input view 1 ltac:(cbn[DUTQueueControlSelectionBindings.DUTQueueControlSelectionBindings.fields iota List.In];tauto).
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Event. subst second.
 exists enqueue,source_store. split;first exact Earlier. split;first exact Event.
 rewrite Same Word Function InputRD InputWEN ControlRD ControlWEN InputFU.
 cbn [DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value
 DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width
 DUTQueuePacketWrite.DUTQueuePacketWrite.input0_field DUTQueuePacketWrite.DUTQueuePacketWrite.input1_field
 DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value DUTQueueFUOrigin.DUTQueueFUOrigin.field_value DUTQueueControlCaptureInput.DUTQueueControlCaptureInput.capture DUTQueueControlIssueBindings.DUTQueueControlIssueBindings.issue DUTQueueControlSelectionBindings.DUTQueueControlSelectionBindings.width DUTQueueControlWrite.DUTQueueControlWrite.input0_field DUTQueueControlWrite.DUTQueueControlWrite.input1_field].
 repeat rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 repeat split;reflexivity.
Qed.
Theorem same_owner_destination choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc 8332%num issue_store=(if is_zero(Store.acc 50659%num source_store)then extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 5) /\
 Store.acc 8333%num issue_store=[::is_zero(Store.acc 50659%num source_store)] /\
 Store.acc 8336%num issue_store=(if is_zero(Store.acc 50659%num source_store)then from_nat 7(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.code f)else from_nat 7 0) /\
 Store.acc 8337%num issue_store=(if is_zero(Store.acc 50659%num source_store)then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Slot Ordinary Active.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue[source_store[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=recorded_fields choices k states tokens stores History owner issue_store At.
 have [words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[source_view[Prefix[Same Captured]]]]]]]. subst source_store.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have Pattern:=ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.reference_pattern view f Ordinary Active.
 rewrite Instruction(ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low source_view)in Pattern.
 have Destination:=DUTBitwiseDestinationIndex.DUTBitwiseDestinationIndex.actual_destination source_view f Ordinary Pattern.
 have Enable:=DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.capture_write_enable source_view f Ordinary Pattern.
 have Field:extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Instruction. unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 11 7 (erefl true:11<32)) (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 11 7 (erefl true:11<64)). reflexivity. }
 rewrite Destination CheckerBitwiseDestination.CheckerBitwiseDestination.fit_destination Field in RD. rewrite Enable CheckerBitwiseDestination.CheckerBitwiseDestination.fit_bit in WEN.
 have [DecodedFunction DecodedFU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.complete_fields source_view f Ordinary Pattern.
 rewrite(DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function source_view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.function_port_source source_view false) !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent DecodedFunction in Function.
 have FinalFunction:Store.acc 8336%num issue_store=(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))then from_nat 7(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.code f)else from_nat 7 0).
 { destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))in Function|-*;rewrite CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat in Function;exact Function. }
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function source_view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source source_view false) !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent DecodedFU fit_fu in FU.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view).
 exact(conj At(conj Earlier(conj Saved(conj Instruction(conj RD(conj WEN(conj FinalFunction FU))))))).
Qed.
Print Assumptions recorded_fields.
Print Assumptions same_owner_destination.
End CheckerBitwiseCompletePacket.
