From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ADDRecordedWritebackFields CheckerBitwiseControlPacket SLTIUCaptureWritebackFields ReferenceSLTIUGuardExclusion ReferenceSLTIUSourceIndices SLTIUSelectedSourceFields.
Module SLTIURecordedWritebackFields.


Lemma from_low32 word:
 andB(low 32 word)(low 32 SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.mask)=ReferenceSLTIUGuardExclusion.ReferenceSLTIUGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34500 ->SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.pattern word.
Proof.
 move=>Match. unfold SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.pattern. apply/eqP.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Mask:low 64 SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.mask=zext 32(low 32 SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.mask) by vm_compute.
 rewrite Mask(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ (size_low _ _))Match.
 reflexivity.
Qed.
Theorem same_owner_selected_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue_store:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->stores owner=Some issue_store ->
 is_zero(Store.acc 34500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 8336%num issue_store=from_nat 7 3 ->
 Store.acc 8332%num issue_store=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 8333%num issue_store=[::true] /\Store.acc 8337%num issue_store=from_nat 3 0.
Proof.
 move=>Slot At Active Selected.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=ADDRecordedWritebackFields.ADDRecordedWritebackFields.recorded_fields choices k states tokens stores History owner issue_store At.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 destruct Capture as[o[i[s[origins[source_view[Prefix[Same Captured]]]]]]]. subst source.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have[Checker[Accept Decode]]:=ReferenceSLTIUSourceIndices.ReferenceSLTIUSourceIndices.active_instruction view Active.
 have Match:=ReferenceSLTIUGuardExclusion.ReferenceSLTIUGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34500 view ReferenceSLTIUGuardExclusion.ReferenceSLTIUGuardExclusion.selected_member Active.
 change(andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32 SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.mask)=ReferenceSLTIUGuardExclusion.ReferenceSLTIUGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34500)in Match.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low source_view)(low_low _ (leqnn 32))in Match.
 have RawPattern:=from_low32 _ Match.
 have Pattern:SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view). exact(proj2(SLTIUSelectedSourceFields.SLTIUSelectedSourceFields.pattern_fit _)RawPattern). }
 rewrite(DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function source_view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.function_port_source source_view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Function.
 have[_[FunctionSize _]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 source_view.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ FunctionSize)in Function.
 have ActualFunction:Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)=from_nat 7 3 by rewrite -Function Selected.
 have[Destination[Enable Unit]]:=SLTIUCaptureWritebackFields.SLTIUCaptureWritebackFields.selected_fields source_view Pattern ActualFunction.
 have Field:extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Instruction. unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 11 7(erefl true:11<32))(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 11 7(erefl true:11<64)). reflexivity. }
 rewrite Destination Field (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 _)) in RD.
 rewrite Enable in WEN. change(Store.acc 8333%num issue_store=[::true])in WEN.
 rewrite Unit in FU. change(Store.acc 8337%num issue_store=from_nat 3 0)in FU.
 exact(conj RD(conj WEN FU)).
Qed.
Print Assumptions same_owner_selected_fields.
End SLTIURecordedWritebackFields.
