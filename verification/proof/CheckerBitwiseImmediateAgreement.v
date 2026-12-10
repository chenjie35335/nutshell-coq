From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceDUTBitwiseFunction DUTBitwiseSourceKinds EXIssueOperandSelection DUTBitwiseImmediateI DUTQueuePayloadOriginIssue DUTSpecialSourceOperands DUTZeroIndexForwarding.
From NutProof Require DUTDecoderLSUNonAtomic DUTQueueFUFunctionOriginIssue DUTQueueFUDecoderRoute ReferenceBitwiseImmediateI ReferenceRFBitwiseData.
Module CheckerBitwiseImmediateAgreement.
Theorem recorded_packet_payload_fu choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue_store :
 stores owner=Some issue_store ->
 exists enqueue source_store,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(8088%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(3333%num)source_store) /\
 Store.acc(8337%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(3347%num)source_store) /\
 forall field,field<5 -> Store.acc(DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field)issue_store=
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value field(DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue false source_store).
Proof.
 intro At.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have [older [inputs [past [prior [view [Past [Same Capture]]]]]]]:=Witness owner issue_store At.
 have [Packets [slot [Bound [Index Fields]]]]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state choices owner past prior Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Issue:is_zero(Store.acc(8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite -Same.
 have [enqueue [second [source_store [Source [Earlier Event]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices owner older inputs past prior view Past Issue.
 have Tail:to_nat(Store.acc(312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=slot.
 { rewrite Index. exact(@to_nat_from_nat_bounded 2 slot Bound). }
 rewrite Tail in Source.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Event. subst second.
 have Payload:=DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.history_issue_payload choices owner older inputs past prior view 1 Past (erefl true).
 rewrite Tail Source in Payload.
 have FUs:=DUTQueueFUOrigin.DUTQueueFUOrigin.same_packet_history_functions choices owner past prior Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have InputFU:Store.acc(8337%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(3347%num)source_store).
 { rewrite Same (DUTQueueFUInput.DUTQueueFUInput.selected_function_input view slot Bound Index)(FUs slot Bound)Source.
   unfold DUTQueueFUOrigin.DUTQueueFUOrigin.field_value.
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 3 _). }
 exists enqueue,source_store. split;first exact Earlier. split;first exact Event.
 split.
 { rewrite Same. exact Payload. }
 split;first exact InputFU.
 intros field Field. rewrite Same (Fields field (DUTQueuePacketOriginIssue.DUTQueuePacketOriginIssue.field_member field Field))(Packets slot field Bound Field)Source.
 unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.

Theorem same_owner_immediate_agreement choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner f issue_store :
 stores owner=Some issue_store ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(8337%num)issue_store=from_nat 3 0 ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8325%num)issue_store)=ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_value f(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros At Slot Ordinary Immediate Active FU0.
 have [enqueue [source_store [Earlier [Capture [Payload [InputFU Fields]]]]]]:=recorded_packet_payload_fu choices k states tokens stores History owner issue_store At.
 have Word:=Fields 0(erefl true). have Index:=Fields 2(erefl true). have Kind:=Fields 4(erefl true).
 change(Store.acc(8378%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(3388%num)source_store))in Word.
 change(Store.acc(8098%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc(3344%num)source_store))in Index.
 change(Store.acc(8102%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(3348%num)source_store))in Kind.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_ [_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite (Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store)in Instruction.
 have Saved:=Capture.
 destruct Capture as [o [i [s [origins [source_view [Prefix [Same Captured]]]]]]]. subst source_store.
 have Pattern:=ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.reference_pattern view f Ordinary Active.
 rewrite Instruction (ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low source_view)in Pattern.
 have [_ DecodedFU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.complete_fields source_view f Ordinary Pattern.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function source_view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source source_view false) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent DecodedFU in InputFU.
 rewrite FU0 in InputFU.
 have Normal:is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=true.
 { destruct(is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))eqn:Check;first reflexivity.
   change(from_nat 3 0=from_nat 3 3)in InputFU. discriminate InputFU. }
 have [_ [ImmediateKind [_ RawKind]]]:=DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.normal_source_kinds source_view f Ordinary Pattern Normal.
 rewrite Immediate in ImmediateKind,RawKind. rewrite RawKind in Kind.
 change(Store.acc(8102%num)issue_store=[::true])in Kind.
 have [_ RawIndex]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract source_view false.
 have [_ Selected]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection source_view false.
 rewrite Selected /DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 ImmediateKind in RawIndex.
 change(Store.acc(3344%num)(ActualRegisterLane.ActualRegisterLane.lane_store source_view)=zeros 5)in RawIndex.
 rewrite RawIndex in Index. change(Store.acc(8098%num)issue_store=zeros 5)in Index.
 have Imm:=DUTBitwiseImmediateI.DUTBitwiseImmediateI.actual_i_immediate source_view f Ordinary Immediate Pattern Normal.
 rewrite Imm in Payload.
 have [issue_origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have [older [issue_inputs [past [prior [issue_view [Past [SameIssue CaptureIssue]]]]]]]:=Witness owner issue_store At.
 have Zero:=Index. rewrite SameIssue in Zero.
 have EX:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46006 issue_view Zero.
 have WB:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46130 issue_view Zero.
 have KindView:=Kind. rewrite SameIssue in KindView.
 have Right:=DUTSpecialSourceOperands.DUTSpecialSourceOperands.right_special_operand issue_view KindView EX WB.
 change(Store.acc(46006%num)(ActualRegisterLane.ActualRegisterLane.lane_store issue_view)=[::false])in EX.
 change(Store.acc(46130%num)(ActualRegisterLane.ActualRegisterLane.lane_store issue_view)=[::false])in WB.
 rewrite -SameIssue in EX,WB,Right.
 have RightValue:Store.acc(8325%num)issue_store=sext 52(extract 31 20(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 {
 rewrite Right Payload Instruction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 64)).
 have Size:size(sext 52(extract 31 20(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))))=64 by rewrite size_sext size_extract.
 have Keep:=low_size(sext 52(extract 31 20(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))).
 rewrite Size in Keep. exact Keep.
 }

 have Ref:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.actual_immediate view f Immediate Active.
 have Shape:ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_value f(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(23896%num)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { destruct f;cbn[DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate]in Immediate;try discriminate Immediate;reflexivity. }
 rewrite Shape Ref RightValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Size:size(sext 52(extract 31 20(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))))=64 by rewrite size_sext size_extract.
 rewrite -{1}Size. exact(low_size _).
Qed.
Print Assumptions same_owner_immediate_agreement.
End CheckerBitwiseImmediateAgreement.
