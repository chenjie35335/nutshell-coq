From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RFIssueZeroOperands RFSelectedRegisterReadAgreement RecordedIssueImmediateFunction LUISelectedSourceFields ReferenceLUIThreeViewFields ReferenceLUIImmediate CSRRegisterSourceKindRoute ADDFunctionFaultClear DUTRawSourceKinds DUTIssueSelectedOperands.
Module LUIRecordedOperands.





Theorem selected_immediate choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue ex1 wb1 ex2 wb2:
 stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc 33982%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 64 ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue)=zeros 64 /\
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue)=Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>At Slot Active Operation Flags.
 have[enqueue[source[Earlier[Capture[Payload[InputFunction[InputFU Fields]]]]]]]:=RecordedIssueImmediateFunction.RecordedIssueImmediateFunction.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Kind:=Fields 4 Logic.eq_refl.
 have Kind1:=Fields 3 Logic.eq_refl. have Index1:=Fields 1 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in Kind.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source)in Instruction.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 have[Valid[Accept Decode]]:=ReferenceLUIInstructionFields.ReferenceLUIInstructionFields.active_instruction view Active.
 have Match:=ReferenceLUIGuardExclusion.ReferenceLUIGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33982 view ReferenceLUIGuardExclusion.ReferenceLUIGuardExclusion.selected_member Active.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low capture)(low_low _ (leqnn 32))in Match.
 have RawPattern:=ReferenceLUIThreeViewFields.ReferenceLUIThreeViewFields.pattern_from_low_match _ Match.
 have Pattern:LUIInstructionClassDecode.LUIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 capture). exact(proj2(LUISelectedSourceFields.LUISelectedSourceFields.pattern_fit _)RawPattern). }
 have Function:=Operation.
 rewrite InputFunction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture false)in Function.
 have Clear:=ADDFunctionFaultClear.ADDFunctionFaultClear.selected_add_fault_clear capture false Function.
 have Class:=LUIInstructionClassDecode.LUIInstructionClassDecode.actual_class capture false Pattern Clear.
 have Lui:DUTRawLUIFlag.DUTRawLUIFlag.is_lui false(ActualRegisterLane.ActualRegisterLane.lane_store capture)=true.
 { change(extract 6 0(MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)))==from_nat 7 55=true).
   rewrite(LUISelectedSourceFields.LUISelectedSourceFields.pattern_opcode _ Pattern)eqxx. reflexivity. }
 have[ActualKind1 ActualKind]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds capture false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in ActualKind1. rewrite Lui /= in ActualKind1.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in ActualKind.
 rewrite Class /SourceKindTableSemantics.SourceKindTableSemantics.immediate_source in ActualKind.
 change(Store.acc 8103%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)))in Kind1.
 rewrite ActualKind1 in Kind1. change(Store.acc 8103%num issue=[::false])in Kind1.
 rewrite ActualKind in Kind. change(Store.acc 8102%num issue=[::true])in Kind.
 have[ZeroIndex _]:=LUISelectedSourceFields.LUISelectedSourceFields.actual_source_fields capture false Pattern Function.
 have[ActualIndex _]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract capture false.
 have[SelectedIndex _]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection capture false.
 rewrite SelectedIndex ZeroIndex in ActualIndex.
 change(Store.acc 8099%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)))in Index1.
 rewrite ActualIndex in Index1. change(Store.acc 8099%num issue=zeros 5)in Index1.
 have IZero:EXIssueOperandSelection.EXIssueOperandSelection.source_index false issue=0.
 { change(to_nat(Store.acc 8099%num issue)=0). by rewrite Index1. }
 have Zero:=RFIssueZeroOperands.RFIssueZeroOperands.recorded_zero choices k states tokens stores History owner issue false At IZero Kind1.
 split.
 - rewrite(RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.recorded_left_selected choices k states tokens stores History owner issue ex1 wb1 ex2 wb2 At Flags Kind1)Zero. vm_compute. reflexivity.
 -
 have Imm:=LUISelectedSourceFields.LUISelectedSourceFields.actual_immediate capture false Pattern Function.
 rewrite Imm in Payload.
 rewrite(ReferenceLUIImmediate.ReferenceLUIImmediate.actual_immediate view Active)Instruction /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind.
 change(LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 8088%num issue))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture))).
 rewrite Payload.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 have Size:size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture)))=64 by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u_payload size_sext size_cat size_nseq size_extract.
 rewrite -{1}Size. exact(low_size _).
Qed.
Print Assumptions selected_immediate.
End LUIRecordedOperands.
