From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CheckerBitwiseCompletePacket ReferenceDUTRVCBitwiseFunction DUTRVCBitwiseDestination CheckerBitwiseDestination CheckerBitwiseIssueFunction DUTQueueControlOriginIssue DUTQueueControlCaptureInput DUTBitwiseDestinationIndex DUTBitwiseDestinationPorts.
From NutProof Require ReferenceCSUBWSourceFields ReferenceCSUBWGuardExclusion CSUBWRawSourceFields CSUBWCaptureDestination CSUBWCaptureFunctionFields CaptureFunction40Fault.
Module CheckerCSUBWCompletePacket.
Theorem same_owner_destination choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc(23511%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc 8332%num issue_store=(if is_zero(Store.acc 50659%num source_store)then DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7else zeros 5) /\
 Store.acc 8333%num issue_store=[::is_zero(Store.acc 50659%num source_store)] /\
 Store.acc 8336%num issue_store=(if is_zero(Store.acc 50659%num source_store)then from_nat 7 40else from_nat 7 0) /\
 Store.acc 8337%num issue_store=(if is_zero(Store.acc 50659%num source_store)then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Slot Active.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue[source_store[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=CheckerBitwiseCompletePacket.CheckerBitwiseCompletePacket.recorded_fields choices k states tokens stores History owner issue_store At.
 have [words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[source_view[Prefix[Same Captured]]]]]]]. subst source_store.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have[Valid Decode]:=ReferenceCSUBWSourceFields.ReferenceCSUBWSourceFields.active_instruction view Active.
 have Match:=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511 view ReferenceCSUBWGuardExclusion.ReferenceCSUBWGuardExclusion.selected_member Active.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low source_view)in Match.
 have RawPattern:=ReferenceCSUBWSourceFields.ReferenceCSUBWSourceFields.pattern_from_low_match _ Match.
 have Pattern:CSUBWInstructionClassDecode.CSUBWInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view). exact(proj2(CSUBWRawSourceFields.CSUBWRawSourceFields.pattern_fit _)RawPattern). }
 have Destination:=CSUBWCaptureDestination.CSUBWCaptureDestination.actual_destination source_view Pattern.
 have Enable:=CSUBWCaptureDestination.CSUBWCaptureDestination.actual_write_port source_view Pattern.
 rewrite Destination -Instruction in RD.
 have RDValue:Store.acc 8332%num issue_store=(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))then DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7 else zeros 5).
 { rewrite RD. destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)));apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
   - unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime. by rewrite size_cat size_from_nat.
   - exact(size_nseq _ _). }
 rewrite Enable CheckerBitwiseDestination.CheckerBitwiseDestination.fit_bit in WEN.
 have [DecodedFunction DecodedFU]:=CaptureFunction40Fault.CaptureFunction40Fault.complete_fields source_view(CSUBWCaptureFunctionFields.CSUBWCaptureFunctionFields.base_fields source_view Pattern).
 rewrite(DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function source_view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.function_port_source source_view false) !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent DecodedFunction in Function.
 have FinalFunction:Store.acc 8336%num issue_store=(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))then from_nat 7 40else from_nat 7 0).
 { destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))in Function|-*;rewrite CheckerBitwiseIssueFunction.CheckerBitwiseIssueFunction.fit_nat in Function;exact Function. }
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function source_view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source source_view false) !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent DecodedFU CheckerBitwiseCompletePacket.CheckerBitwiseCompletePacket.fit_fu in FU.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view).
 exact(conj At(conj Earlier(conj Saved(conj Instruction(conj RDValue(conj WEN(conj FinalFunction FU))))))).
Qed.

End CheckerCSUBWCompletePacket.
