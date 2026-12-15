From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RFIssueZeroOperands RFSelectedRegisterReadAgreement RecordedIssueImmediateFunction CSRRegisterSourceKindRoute ADDFunctionFaultClear DUTIssueSelectedOperands.
From NutProof Require CBasicImmediatePacketPattern CBasicImmediateRawSourceFields CBasicImmediateLookup ReferenceCLUIActualImmediate.
Module CLUIRecordedOperands.



Theorem selected_immediate choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue ex1 wb1 ex2 wb2:
 stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc 26510%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7 64 ->
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 ->
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue)=zeros 64 /\
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue)=Store.acc 26581%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>At Slot Active Operation Flags.
 have[enqueue[source[Earlier[Capture[Payload[InputFunction[InputFU Fields]]]]]]]:=RecordedIssueImmediateFunction.RecordedIssueImmediateFunction.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Kind:=Fields 4 Logic.eq_refl.
 have Kind1:=Fields 3 Logic.eq_refl. have Index1:=Fields 1 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in Kind.
 change(Store.acc 8103%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num source))in Kind1.
 change(Store.acc 8099%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num source))in Index1.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source)in Instruction.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 have Pattern:=CBasicImmediatePacketPattern.CBasicImmediatePacketPattern.capture_pattern choices phase previous inputs states _ _ _ _ view capture CBasicImmediateSelection.CBasicImmediateSelection.CLUI Active Instruction.
 have Function:=Operation.
 rewrite InputFunction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture false)in Function.
 have Clear:=ADDFunctionFaultClear.ADDFunctionFaultClear.selected_add_fault_clear capture false Function.
 have[RawK1 RawK2]:=CBasicImmediateRawSourceFields.CBasicImmediateRawSourceFields.normal_source_kinds capture CBasicImmediateSelection.CBasicImmediateSelection.CLUI Pattern Clear.
 rewrite RawK1 in Kind1. change(Store.acc 8103%num issue=[::false])in Kind1.
 rewrite RawK2 in Kind. change(Store.acc 8102%num issue=[::true])in Kind.
 have[RawIndex _]:=CBasicImmediateRawSourceFields.CBasicImmediateRawSourceFields.normal_indices capture CBasicImmediateSelection.CBasicImmediateSelection.CLUI Pattern Clear.
 rewrite RawIndex in Index1. change(Store.acc 8099%num issue=zeros 5)in Index1.
 have IZero:EXIssueOperandSelection.EXIssueOperandSelection.source_index false issue=0.
 { change(to_nat(Store.acc 8099%num issue)=0). by rewrite Index1. }
 have Zero:=RFIssueZeroOperands.RFIssueZeroOperands.recorded_zero choices k states tokens stores History owner issue false At IZero Kind1.
 split.
 - rewrite(RFSelectedRegisterReadAgreement.RFSelectedRegisterReadAgreement.recorded_left_selected choices k states tokens stores History owner issue ex1 wb1 ex2 wb2 At Flags Kind1)Zero. vm_compute. reflexivity.
 - have Imm:=CBasicImmediateLookup.CBasicImmediateLookup.actual_immediate capture CBasicImmediateSelection.CBasicImmediateSelection.CLUI Pattern.
   rewrite Imm in Payload.
   rewrite(ReferenceCLUIActualImmediate.ReferenceCLUIActualImmediate.actual_result view Active)Instruction /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind.
   change(LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 8088%num issue))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture))).
   rewrite Payload.
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
   have Size:size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture)))=64.
   { set word:=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture).
     by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui_payload size_sext(size_cat(nseq 12 false)(cat(extract 6 2 word)(extract 12 12 word)))(size_cat(extract 6 2 word)(extract 12 12 word))size_nseq !size_extract. }
   rewrite -{1}Size. exact(low_size _).
Qed.
End CLUIRecordedOperands.
