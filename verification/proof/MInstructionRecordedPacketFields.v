From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MInstructionSourceFields MInstructionCaptureNormal RecordedIssueImmediateFunction.
Module MInstructionRecordedPacketFields.





Theorem recorded_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) op owner issue:
 stores owner=Some issue ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 2 ->
 MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 8378%num issue) ->
 Store.acc 8336%num issue=from_nat 7(MInstructionFamilyDecode.MInstructionFamilyDecode.function op) /\
 Store.acc 8103%num issue=[::false] /\ Store.acc 8102%num issue=[::false] /\
 Store.acc 8099%num issue=extract 19 15(Store.acc 8378%num issue) /\
 Store.acc 8098%num issue=extract 24 20(Store.acc 8378%num issue).
Proof.
 move=>At FU Pattern.
 have[enqueue[source[Earlier[Capture[Payload[Function[InputFU Fields]]]]]]]:=
 RecordedIssueImmediateFunction.RecordedIssueImmediateFunction.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 (erefl true).
 have Index1:=Fields 1 (erefl true). have Index2:=Fields 2 (erefl true).
 have Kind1:=Fields 3 (erefl true). have Kind2:=Fields 4 (erefl true).
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8099%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num source))in Index1.
 change(Store.acc 8098%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3344%num source))in Index2.
 change(Store.acc 8103%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num source))in Kind1.
 change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in Kind2.
 rewrite Word in Pattern. apply(proj1(MInstructionSourceFields.MInstructionSourceFields.pattern_fit op _))in Pattern.
 rewrite InputFU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in FU.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 have[Clear CaptureFunction]:=MInstructionCaptureNormal.MInstructionCaptureNormal.from_actual_fu2 capture op Pattern FU.
 have Class:=MInstructionFamilyDecode.MInstructionFamilyDecode.actual_class capture op false Pattern Clear.
 have[Left Right]:=MInstructionSourceFields.MInstructionSourceFields.actual_source_fields capture op Pattern FU.
 have[Read1 Read2]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract capture false.
 have[Select1 Select2]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection capture false.
 rewrite Select1 Left in Read1. rewrite Select2 Right in Read2.
 have[K1 K2]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds capture false.
 have C1:DUTRawSourceKinds.DUTRawSourceKinds.kind1 false(ActualRegisterLane.ActualRegisterLane.lane_store capture)=false.
 { by rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind1 Class /SourceKindTableSemantics.SourceKindTableSemantics.pc_source andbF. }
 have C2:DUTRawSourceKinds.DUTRawSourceKinds.kind2 false(ActualRegisterLane.ActualRegisterLane.lane_store capture)=false.
 { by rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind2 Class /SourceKindTableSemantics.SourceKindTableSemantics.immediate_source. }
 rewrite C1 in K1. rewrite C2 in K2.
 change(Store.acc 3349%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)=[::false])in K1.
 change(Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)=[::false])in K2.
 cbn[DUTRawRegisterSource.DUTRawRegisterSource.index1]in Read1.
 cbn[DUTRawRegisterSource.DUTRawRegisterSource.index2]in Read2.
 rewrite K1 in Kind1. rewrite K2 in Kind2.
 rewrite Read1 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Index1. rewrite Read2 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Index2.
 split;first by rewrite Function CaptureFunction.
 split;first exact Kind1. split;first exact Kind2. split.
 - rewrite Index1 Word /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15(erefl true)).
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(size_extract 19 15 _)).
 - rewrite Index2 Word /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 24 20(erefl true)).
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(size_extract 24 20 _)).
Qed.
Print Assumptions recorded_fields.
End MInstructionRecordedPacketFields.
