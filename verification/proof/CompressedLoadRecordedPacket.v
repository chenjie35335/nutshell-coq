From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CompressedMemoryCaptureDestination CompressedMemoryRecordedFunction CheckerBitwiseCompletePacket CompressedMemoryLsuInputFields.
Module CompressedLoadRecordedPacket.
Lemma destination_capture op word:
 CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=
 CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(LoCircuit.LoCircuit.fit(Fuint 64)word).
Proof.
 destruct op;unfold CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination;
 rewrite ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field word 4 2 Logic.eq_refl) ?(MscratchInstructionFields.MscratchInstructionFields.same_token_field word 11 7 Logic.eq_refl);reflexivity.
Qed.
Theorem actual_recorded_packet choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue op:
 stores owner=Some issue ->Store.acc 8337%num issue=from_nat 3 1 ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 8378%num issue) ->
 Store.acc 8332%num issue=CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination op(Store.acc 8378%num issue) /\
 Store.acc 8333%num issue=[::true] /\
 Store.acc 8336%num issue=from_nat 7(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.function op).
Proof.
 move=>At FU Load Pattern.
 have Function:=CompressedMemoryRecordedFunction.CompressedMemoryRecordedFunction.actual_recorded_function choices k states tokens stores History owner issue op At FU Pattern.
 have[enqueue[source[Earlier[Event[Word[RD[WEN[InputFunction InputFU]]]]]]]]:=CheckerBitwiseCompletePacket.CheckerBitwiseCompletePacket.recorded_fields choices k states tokens stores History owner issue At.
 destruct Event as[older[input[past[origins[view[Prefix[Same Captured]]]]]]]. subst source.
 have RawPattern:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Word /CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _(Logic.eq_refl true:64<=64))in Pattern.
   unfold CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB. exact Pattern. }
 have SourceFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 by rewrite -InputFU FU.
 have Clear:=DUTMemoryZeroWriteOperandDecode.DUTMemoryZeroWriteOperandDecode.lsu_input_no_fault view SourceFU.
 have Destination:=CompressedMemoryCaptureDestination.CompressedMemoryCaptureDestination.actual_destination view op RawPattern.
 have Enable:=CompressedMemoryCaptureDestination.CompressedMemoryCaptureDestination.actual_write_port view op RawPattern.
 rewrite Clear Load /= in Destination,Enable.
 split.
 - rewrite RD Destination(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (CompressedMemoryDestinationLookup.CompressedMemoryDestinationLookup.destination_size op _)).
   rewrite /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction(destination_capture op _) -Word. reflexivity.
 - split;last exact Function. by rewrite WEN Enable.
Qed.
End CompressedLoadRecordedPacket.
