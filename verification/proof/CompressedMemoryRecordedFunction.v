From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CompressedMemoryFunctionFault CompressedMemoryCaptureDecode CompressedMemoryLsuInputFields RecordedIssueImmediateFunction CSRRegisterSourceKindRoute DUTMemoryZeroWriteOperandDecode.
Module CompressedMemoryRecordedFunction.
Theorem actual_recorded_function choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue op:
 stores owner=Some issue ->Store.acc 8337%num issue=from_nat 3 1 ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 8378%num issue) ->
 Store.acc 8336%num issue=from_nat 7(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.function op).
Proof.
 move=>At FU Pattern.
 have[enqueue[source[Earlier[Event[Payload[InputFunction[InputFU Fields]]]]]]]:=RecordedIssueImmediateFunction.RecordedIssueImmediateFunction.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 destruct Event as[older[input[past[origins[view[Prefix[Same Captured]]]]]]]. subst source.
 have RawPattern:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Word /CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _(Logic.eq_refl true:64<=64))in Pattern.
   unfold CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB. exact Pattern. }
 have SourceFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 by rewrite -InputFU FU.
 have Clear:=DUTMemoryZeroWriteOperandDecode.DUTMemoryZeroWriteOperandDecode.lsu_input_no_fault view SourceFU.
 have[BaseFunction[BaseFU _]]:=CompressedMemoryCaptureDecode.CompressedMemoryCaptureDecode.base_fields view op RawPattern.
 have[Function _]:=CompressedMemoryFunctionFault.CompressedMemoryFunctionFault.complete_fields view op(conj BaseFunction BaseFU).
 by rewrite InputFunction(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false)Function Clear.
Qed.
End CompressedMemoryRecordedFunction.
