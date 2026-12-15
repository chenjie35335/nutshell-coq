From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTIssueSelectedOperands AUIPCSelectedSourceFields AUIPCCaptureFunctionFields RecordedIssuePCImmediatePacket IssuePacketPCSpecialValue CSRRegisterSourceKindRoute.
Module AUIPCRecordedSpecialOperands.








Theorem selected_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue ex1 wb1 ex2 wb2:
 stores owner=Some issue ->AUIPCInstructionClassDecode.AUIPCInstructionClassDecode.pattern(Store.acc 8378%num issue) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 exists enqueue source,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 AUIPCInstructionClassDecode.AUIPCInstructionClassDecode.pattern(Store.acc 3388%num source) /\is_zero(Store.acc 50659%num source)=true /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 3387%num source) /\
 Store.acc 8336%num issue=from_nat 7 64 /\
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue)=CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 8141%num issue) /\
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(Store.acc 8378%num issue).
Proof.
 move=>At Pattern InputFU.
 have[enqueue[source[Earlier[Capture[PacketPC[Payload[InputFunction[PacketFU Fields]]]]]]]]:=RecordedIssuePCImmediatePacket.RecordedIssuePCImmediatePacket.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Kind2:=Fields 4 Logic.eq_refl. have Kind1:=Fields 3 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in Kind2.
 change(Store.acc 8103%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num source))in Kind1.
 rewrite Word in Pattern. apply(proj1(AUIPCSelectedSourceFields.AUIPCSelectedSourceFields.pattern_fit _))in Pattern.
 rewrite PacketFU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in InputFU.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have[Clear Function]:=AUIPCCaptureFunctionFields.AUIPCCaptureFunctionFields.fitted_input_fu_zero_function capture Pattern InputFU.
 have ActualFunction:Store.acc 49908%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)=from_nat 7 64.
 { rewrite -(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture false). exact Function. }
 have Class:=AUIPCInstructionClassDecode.AUIPCInstructionClassDecode.actual_class capture false Pattern Clear.
 have NotLUI:DUTRawLUIFlag.DUTRawLUIFlag.is_lui false(ActualRegisterLane.ActualRegisterLane.lane_store capture)=false.
 { change(extract 6 0(MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)))==from_nat 7 55=false).
   rewrite(AUIPCSelectedSourceFields.AUIPCSelectedSourceFields.pattern_opcode _ Pattern). reflexivity. }
 have[RawKind1 RawKind2]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds capture false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in RawKind1. rewrite NotLUI Class in RawKind1.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in RawKind2. rewrite Class in RawKind2.
 rewrite RawKind1 in Kind1. change(Store.acc 8103%num issue=[::true])in Kind1.
 rewrite RawKind2 in Kind2. change(Store.acc 8102%num issue=[::true])in Kind2.
 have DecodedImm:=AUIPCSelectedSourceFields.AUIPCSelectedSourceFields.actual_immediate capture false Pattern ActualFunction.
 have SameImm:DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(Store.acc 8378%num issue)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { rewrite Word /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u_payload /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 31 12 Logic.eq_refl)
   (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 31 12 Logic.eq_refl).
   rewrite(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 31 12 Logic.eq_refl). reflexivity. }
 have Size:size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture)))=64 by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u_payload size_sext size_cat size_nseq size_extract.
 have PCValue:=IssuePacketPCSpecialValue.IssuePacketPCSpecialValue.recorded choices k states tokens stores History owner issue At.
 exists enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store capture).
 split;first exact Earlier. split;first exact Saved. split;first exact Pattern. split;first exact Clear. split;first exact PacketPC.
 split;first by rewrite InputFunction Function.
 split.
 - rewrite /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind1 PCValue /CommitPCContract.CommitPCContract.pc_sign_extension39 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)). reflexivity.
 - rewrite /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind2 Payload DecodedImm SameImm !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)). by rewrite -Size low_size.
Qed.
End AUIPCRecordedSpecialOperands.
