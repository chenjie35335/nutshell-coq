From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseControlPacket ADDCaptureWritebackFields ReferenceADDGuardExclusion ReferenceADDSourceIndices ADDSelectedSourceFields.
Module ADDRecordedWritebackFields.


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
 DUTQueueFUOrigin.DUTQueueFUOrigin.field_value DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value DUTQueueControlCaptureInput.DUTQueueControlCaptureInput.capture DUTQueueControlIssueBindings.DUTQueueControlIssueBindings.issue DUTQueueControlSelectionBindings.DUTQueueControlSelectionBindings.width DUTQueueControlWrite.DUTQueueControlWrite.input0_field DUTQueueControlWrite.DUTQueueControlWrite.input1_field].
 repeat rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 repeat split;reflexivity.
Qed.
Lemma from_low32 word:
 andB(low 32 word)(low 32 ADDInstructionClassDecode.ADDInstructionClassDecode.mask)=from_nat 32 51 ->ADDInstructionClassDecode.ADDInstructionClassDecode.pattern word.
Proof.
 move=>Match. unfold ADDInstructionClassDecode.ADDInstructionClassDecode.pattern. apply/eqP.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Mask:low 64 ADDInstructionClassDecode.ADDInstructionClassDecode.mask=zext 32(low 32 ADDInstructionClassDecode.ADDInstructionClassDecode.mask) by vm_compute.
 rewrite Mask(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ (size_low _ _))Match.
 reflexivity.
Qed.
Theorem same_owner_selected_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue_store:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue_store ->
 is_zero(Store.acc 33834%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 8336%num issue_store=from_nat 7 64 ->
 Store.acc 8332%num issue_store=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 8333%num issue_store=[::true] /\Store.acc 8337%num issue_store=from_nat 3 0.
Proof.
 move=>Slot At Active Selected.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=recorded_fields choices k states tokens stores History owner issue_store At.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 destruct Capture as[o[i[s[origins[source_view[Prefix[Same Captured]]]]]]]. subst source.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have[Checker[Accept Decode]]:=ReferenceADDSourceIndices.ReferenceADDSourceIndices.active_instruction view Active.
 have Match:=ReferenceADDGuardExclusion.ReferenceADDGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33834 view ReferenceADDGuardExclusion.ReferenceADDGuardExclusion.selected_member Active.
 change(andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32 ADDInstructionClassDecode.ADDInstructionClassDecode.mask)=from_nat 32 51)in Match.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low source_view)(low_low _ (leqnn 32))in Match.
 have RawPattern:=from_low32 _ Match.
 have Pattern:ADDInstructionClassDecode.ADDInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view). exact(proj2(ADDSelectedSourceFields.ADDSelectedSourceFields.pattern_fit _)RawPattern). }
 rewrite(DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function source_view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.function_port_source source_view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Function.
 have[_[FunctionSize _]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 source_view.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ FunctionSize)in Function.
 have ActualFunction:Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)=from_nat 7 64 by rewrite -Function Selected.
 have[Destination[Enable Unit]]:=ADDCaptureWritebackFields.ADDCaptureWritebackFields.selected_fields source_view Pattern ActualFunction.
 have Field:extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Instruction. unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 11 7(erefl true:11<32))(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 11 7(erefl true:11<64)). reflexivity. }
 rewrite Destination Field (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 _)) in RD.
 rewrite Enable in WEN. change(Store.acc 8333%num issue_store=[::true])in WEN.
 rewrite Unit in FU. change(Store.acc 8337%num issue_store=from_nat 3 0)in FU.
 exact(conj RD(conj WEN FU)).
Qed.
Print Assumptions same_owner_selected_fields.
End ADDRecordedWritebackFields.
