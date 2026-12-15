From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RecordedIssueImmediateFunction ADDISelectedSourceFields ReferenceADDIThreeViewFields ReferenceADDIImmediate CSRRegisterSourceKindRoute ADDFunctionFaultClear DUTRawSourceKinds DUTIssueSelectedOperands.
Module ADDIRecordedImmediate.





Theorem selected_immediate choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue ex wb:
 stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc 34651%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 64 ->
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex wb issue)=Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>At Slot Active Accept Operation.
 have[enqueue[source[Earlier[Capture[Payload[InputFunction[InputFU Fields]]]]]]]:=RecordedIssueImmediateFunction.RecordedIssueImmediateFunction.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Kind:=Fields 4 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in Kind.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source)in Instruction.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 have[Valid Decode]:=ReferenceADDIInstructionFields.ReferenceADDIInstructionFields.active_instruction view Active Accept.
 have Match:=ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651 view ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.selected_member Active.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low capture)(low_low _ (leqnn 32))in Match.
 have RawPattern:=ReferenceADDIThreeViewFields.ReferenceADDIThreeViewFields.pattern_from_low_match _ Match.
 have Pattern:ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 capture). exact(proj2(ADDISelectedSourceFields.ADDISelectedSourceFields.pattern_fit _)RawPattern). }
 have Function:=Operation.
 rewrite InputFunction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture false)in Function.
 have Clear:=ADDFunctionFaultClear.ADDFunctionFaultClear.selected_add_fault_clear capture false Function.
 have Class:=ADDIInstructionClassDecode.ADDIInstructionClassDecode.actual_class capture false Pattern Clear.
 have[_ ActualKind]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds capture false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in ActualKind.
 rewrite Class /SourceKindTableSemantics.SourceKindTableSemantics.immediate_source in ActualKind.
 rewrite ActualKind in Kind. change(Store.acc 8102%num issue=[::true])in Kind.
 have Imm:=ADDISelectedSourceFields.ADDISelectedSourceFields.actual_immediate capture false Pattern Function.
 rewrite Imm in Payload.
 rewrite(ReferenceADDIImmediate.ReferenceADDIImmediate.actual_immediate view Active Accept)Instruction /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind.
 change(LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 8088%num issue))=sext 52(extract 31 20(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture)))).
 rewrite Payload.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 have Size:size(sext 52(extract 31 20(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture))))=64 by rewrite size_sext size_extract.
 rewrite -{1}Size. exact(low_size _).
Qed.
Print Assumptions selected_immediate.
End ADDIRecordedImmediate.
