From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryStoreDecodedFields CheckerBitwiseImmediateAgreement EXFunctionIssueWitness DUTQueuePayloadCaptureInput MemoryZeroStoreInstruction.
Module DUTMemoryStoreRecordedFields.
Theorem recorded_store_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue:
 stores owner=Some issue ->Store.acc 8337%num issue=from_nat 3 1 ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue) ->
 Store.acc 8103%num issue=[::false] /\
 Store.acc 8099%num issue=extract 19 15(Store.acc 8378%num issue) /\
 Store.acc 8323%num issue=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 8378%num issue).
Proof.
 move=>At FU[size[Bound Pattern]].
 have[enqueue[source[Earlier[Event[Payload[InputFU Fields]]]]]]:=CheckerBitwiseImmediateAgreement.CheckerBitwiseImmediateAgreement.recorded_packet_payload_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0(erefl true).
 have Index:=Fields 1(erefl true). have Kind:=Fields 3(erefl true).
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8099%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num source))in Index.
 change(Store.acc 8103%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num source))in Kind.
 destruct Event as[older[input[past[origins[view[Prefix[Same Captured]]]]]]]. subst source.
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
 have RawPattern:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern size(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Word in Pattern. rewrite Raw ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Pattern.
   unfold MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern in Pattern|-*.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<= 64))in Pattern. exact Pattern. }
 have SourceFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 by rewrite -InputFU FU.
 have[ActualKind[ActualIndex ActualImm]]:=DUTMemoryStoreDecodedFields.DUTMemoryStoreDecodedFields.actual_store_fields view size Bound RawPattern SourceFU.
 have[KindValue _]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 have[RawRead _]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract view false.
 have[Selected _]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection view false.
 rewrite ActualKind in KindValue. rewrite KindValue in Kind.
 split;first exact Kind.
 split.
 - rewrite Index RawRead Selected ActualIndex.
   unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15(erefl true)).
   change(LoCircuit.LoCircuit.fit(Fuint 5)(extract 19 15(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))=extract 19 15(Store.acc 8378%num issue)).
   rewrite -Word. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _(size_extract 19 15 _)).
 - have[origins0[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
   have[io[ii[ip[iorigins[iv[IH[ISame ICapture]]]]]]]:=Witness owner issue At.
   have Capture:=DUTQueuePayloadCaptureInput.DUTQueuePayloadCaptureInput.actual_capture_input iv 1 ltac:(cbn[DUTQueuePayloadSelectionBindings.DUTQueuePayloadSelectionBindings.fields iota List.In];tauto).
   change(Store.acc 8323%num(ActualRegisterLane.ActualRegisterLane.lane_store iv)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8088%num(ActualRegisterLane.ActualRegisterLane.lane_store iv)))in Capture.
   rewrite -ISame in Capture. rewrite Capture Payload ActualImm !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s_payload.
   unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 11 7(erefl true))(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 31 25(erefl true)).
   change(LoCircuit.LoCircuit.fit(Fuint 64)(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 8378%num issue)).
   rewrite -Word. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
   rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s_value.
   exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50209 _).
Qed.
Print Assumptions recorded_store_fields.
End DUTMemoryStoreRecordedFields.
