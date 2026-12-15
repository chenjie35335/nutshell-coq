From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemoryDecodeSelection CompressedMemoryLsuInputFields CompressedMemoryImmediateFields CheckerBitwiseImmediateAgreement EXFunctionIssueWitness DUTQueuePayloadCaptureInput DUTQueuePayloadSelectionBindings DUTImmediatePayloadFormats DUTRawRegisterSource MscratchInstructionFields ParameterizedRFTransitionCone DecoderMaskProjection ALUWritebackPipelineContracts.
Module CompressedMemoryRecordedFields.
Lemma source_size op word:size(CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op word)=5.
Proof. destruct op;unfold CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index;rewrite ?(size_cat (extract 9 7 word)(from_nat 2 1)) ?size_extract ?size_from_nat;reflexivity. Qed.
Lemma data_size op word:size(CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index op word)=5.
Proof. destruct op;unfold CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index;rewrite ?(size_cat (extract 4 2 word)(from_nat 2 1)) ?size_extract ?size_from_nat ?size_zeros;reflexivity. Qed.
Lemma source_capture op word:CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op(MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op(LoCircuit.LoCircuit.fit(Fuint 64)word).
Proof. destruct op;unfold CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index;rewrite ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 9 7 Logic.eq_refl);reflexivity. Qed.
Lemma data_capture op word:CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index op(MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index op(LoCircuit.LoCircuit.fit(Fuint 64)word).
Proof. destruct op;unfold CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index;rewrite ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 4 2 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 6 2 Logic.eq_refl);reflexivity. Qed.
Lemma immediate_capture op word:CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.immediate op(MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.immediate op(LoCircuit.LoCircuit.fit(Fuint 64)word).
Proof.
 destruct op;unfold CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.immediate,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp_payload,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp_payload;
 rewrite ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 6 6 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 12 10 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 5 5 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 6 5 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 6 4 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 12 12 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 3 2 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 4 2 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 12 9 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 8 7 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 9 7 Logic.eq_refl);reflexivity.
Qed.
Theorem recorded_memory_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue op:
 stores owner=Some issue ->Store.acc 8337%num issue=from_nat 3 1 ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 8378%num issue) ->
 Store.acc 8103%num issue=[::false] /\
 Store.acc 8102%num issue=[::~~CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op] /\
 Store.acc 8099%num issue=CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.source_index op(Store.acc 8378%num issue) /\
 Store.acc 8098%num issue=CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index op(Store.acc 8378%num issue) /\
 Store.acc 8323%num issue=CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.immediate op(Store.acc 8378%num issue).
Proof.
 move=>At FU Pattern.
 have[enqueue[source[Earlier[Event[Payload[InputFU Fields]]]]]]:=CheckerBitwiseImmediateAgreement.CheckerBitwiseImmediateAgreement.recorded_packet_payload_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0(erefl true).
 have Index:=Fields 1(erefl true). have Kind:=Fields 3(erefl true).
 have DataIndex:=Fields 2(erefl true). have DataKind:=Fields 4(erefl true).
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8099%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num source))in Index.
 change(Store.acc 8098%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3344%num source))in DataIndex.
 change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in DataKind.
 change(Store.acc 8103%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num source))in Kind.
 destruct Event as[older[input[past[origins[view[Prefix[Same Captured]]]]]]]. subst source.
 have RawPattern:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Word /CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _(Logic.eq_refl true:64<=64))in Pattern. unfold CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB. exact Pattern. }
 have SourceFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 by rewrite -InputFU FU.
 have[Clear[ActualKind[ActualDataKind[ActualIndex[ActualDataIndex[ActualImm _]]]]]]:=CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.actual_lsu_fields view op RawPattern SourceFU.
 rewrite ActualKind in Kind. change(Store.acc 8103%num issue=[::false])in Kind.
 rewrite ActualDataKind(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 [::~~CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op] Logic.eq_refl)in DataKind.
 split;first exact Kind. split;first exact DataKind. split.
 - rewrite Index ActualIndex. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (source_size op _)).
   unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite(source_capture op _) -Word. reflexivity.
 - split.
   + rewrite DataIndex ActualDataIndex(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (data_size op _)).
     unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
     rewrite(data_capture op _) -Word. reflexivity.
   + have[origins0[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
   have[io[ii[ip[iorigins[iv[IH[ISame ICapture]]]]]]]:=Witness owner issue At.
   have Capture:=DUTQueuePayloadCaptureInput.DUTQueuePayloadCaptureInput.actual_capture_input iv 1 ltac:(cbn[DUTQueuePayloadSelectionBindings.DUTQueuePayloadSelectionBindings.fields iota List.In];tauto).
   change(Store.acc 8323%num(ActualRegisterLane.ActualRegisterLane.lane_store iv)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8088%num(ActualRegisterLane.ActualRegisterLane.lane_store iv)))in Capture.
   rewrite -ISame in Capture. rewrite Capture Payload ActualImm !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite(immediate_capture op _) -Word.
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _(CompressedMemoryImmediateFields.CompressedMemoryImmediateFields.immediate_size op _)).
Qed.
Print Assumptions recorded_memory_fields.
End CompressedMemoryRecordedFields.
