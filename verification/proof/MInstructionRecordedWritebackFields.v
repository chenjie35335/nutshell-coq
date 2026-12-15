From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MInstructionCaptureWritebackFields MInstructionRecordedPacketFields ADDRecordedWritebackFields.
Module MInstructionRecordedWritebackFields.




Theorem recorded_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)op owner issue:
 stores owner=Some issue ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 2 ->
 MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 8378%num issue) ->
 Store.acc 8332%num issue=extract 11 7(Store.acc 8378%num issue) /\
 Store.acc 8333%num issue=[::true] /\
 Store.acc 8336%num issue=from_nat 7(MInstructionFamilyDecode.MInstructionFamilyDecode.function op) /\
 Store.acc 8337%num issue=from_nat 3 2.
Proof.
 move=>At InputFU Pattern.
 have[DecodedFunction _]:=MInstructionRecordedPacketFields.MInstructionRecordedPacketFields.recorded_fields choices k states tokens stores History op owner issue At InputFU Pattern.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=ADDRecordedWritebackFields.ADDRecordedWritebackFields.recorded_fields choices k states tokens stores History owner issue At.
 rewrite Word in Pattern. apply(proj1(MInstructionSourceFields.MInstructionSourceFields.pattern_fit op _))in Pattern.
 rewrite FU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in InputFU.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 have[Destination[Enable Unit]]:=MInstructionCaptureWritebackFields.MInstructionCaptureWritebackFields.selected_fields capture op Pattern InputFU.
 have Field:extract 11 7(Store.acc 8378%num issue)=extract 11 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { by rewrite Word(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 capture)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 11 7(Logic.eq_refl true:11<64)). }
 rewrite Destination(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 _))-Field in RD.
 rewrite Enable in WEN. change(Store.acc 8333%num issue=[::true])in WEN.
 rewrite Unit in FU. change(Store.acc 8337%num issue=from_nat 3 2)in FU.
 exact(conj RD(conj WEN(conj DecodedFunction FU))).
Qed.
Print Assumptions recorded_fields.
End MInstructionRecordedWritebackFields.
