From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CStackImmediateRawSourceFields CStackImmediateSourceTags DUTCAndiImmediate DUTImmediatePayloadFormats.
Module CStackImmediateLookup.

Local Opaque LoCircuit.LoCircuit.fit.
Lemma spn_lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store)= 14 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
Proof.
 move=>Tag Compressed.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900. rewrite Compressed.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50010,
 DUTImmediateLookup.DUTImmediateLookup.value_50013,
 DUTImmediateLookup.DUTImmediateLookup.value_50014,
 DUTImmediateLookup.DUTImmediateLookup.value_50046,
 DUTImmediateLookup.DUTImmediateLookup.guard_50046,
 DUTImmediateLookup.DUTImmediateLookup.value_50015,
 DUTImmediateLookup.DUTImmediateLookup.value_50016,
 DUTImmediateLookup.DUTImmediateLookup.value_50048,
 DUTImmediateLookup.DUTImmediateLookup.guard_50048,
 DUTImmediateLookup.DUTImmediateLookup.value_50017,
 DUTImmediateLookup.DUTImmediateLookup.value_50018,
 DUTImmediateLookup.DUTImmediateLookup.value_50050,
 DUTImmediateLookup.DUTImmediateLookup.guard_50050,
 DUTImmediateLookup.DUTImmediateLookup.value_50019,
 DUTImmediateLookup.DUTImmediateLookup.value_50020,
 DUTImmediateLookup.DUTImmediateLookup.value_50052,
 DUTImmediateLookup.DUTImmediateLookup.guard_50052,
 DUTImmediateLookup.DUTImmediateLookup.value_50021,
 DUTImmediateLookup.DUTImmediateLookup.value_50022,
 DUTImmediateLookup.DUTImmediateLookup.value_50054,
 DUTImmediateLookup.DUTImmediateLookup.guard_50054,
 DUTImmediateLookup.DUTImmediateLookup.value_50023,
 DUTImmediateLookup.DUTImmediateLookup.value_50024,
 DUTImmediateLookup.DUTImmediateLookup.value_50056,
 DUTImmediateLookup.DUTImmediateLookup.guard_50056,
 DUTImmediateLookup.DUTImmediateLookup.value_50025,
 DUTImmediateLookup.DUTImmediateLookup.value_50026,
 DUTImmediateLookup.DUTImmediateLookup.value_50058,
 DUTImmediateLookup.DUTImmediateLookup.guard_50058,
 DUTImmediateLookup.DUTImmediateLookup.value_50027,
 DUTImmediateLookup.DUTImmediateLookup.value_50028,
 DUTImmediateLookup.DUTImmediateLookup.value_50060,
 DUTImmediateLookup.DUTImmediateLookup.guard_50060,
 DUTImmediateLookup.DUTImmediateLookup.value_50029,
 DUTImmediateLookup.DUTImmediateLookup.value_50030,
 DUTImmediateLookup.DUTImmediateLookup.value_50062,
 DUTImmediateLookup.DUTImmediateLookup.guard_50062,
 DUTImmediateLookup.DUTImmediateLookup.value_50031,
 DUTImmediateLookup.DUTImmediateLookup.value_50032,
 DUTImmediateLookup.DUTImmediateLookup.value_50064,
 DUTImmediateLookup.DUTImmediateLookup.guard_50064,
 DUTImmediateLookup.DUTImmediateLookup.value_50033,
 DUTImmediateLookup.DUTImmediateLookup.value_50034,
 DUTImmediateLookup.DUTImmediateLookup.value_50066,
 DUTImmediateLookup.DUTImmediateLookup.guard_50066,
 DUTImmediateLookup.DUTImmediateLookup.value_50035,
 DUTImmediateLookup.DUTImmediateLookup.value_50036,
 DUTImmediateLookup.DUTImmediateLookup.value_50068,
 DUTImmediateLookup.DUTImmediateLookup.guard_50068,
 DUTImmediateLookup.DUTImmediateLookup.value_50037,
 DUTImmediateLookup.DUTImmediateLookup.value_50038,
 DUTImmediateLookup.DUTImmediateLookup.value_50070,
 DUTImmediateLookup.DUTImmediateLookup.guard_50070,
 DUTImmediateLookup.DUTImmediateLookup.value_50039,
 DUTImmediateLookup.DUTImmediateLookup.value_50040,
 DUTImmediateLookup.DUTImmediateLookup.value_50072,
 DUTImmediateLookup.DUTImmediateLookup.guard_50072,
 DUTImmediateLookup.DUTImmediateLookup.value_50041,
 DUTImmediateLookup.DUTImmediateLookup.value_50042,
 DUTImmediateLookup.DUTImmediateLookup.value_50074,
 DUTImmediateLookup.DUTImmediateLookup.guard_50074,
 DUTImmediateLookup.DUTImmediateLookup.value_50043,
 DUTImmediateLookup.DUTImmediateLookup.value_50044,
 DUTImmediateLookup.DUTImmediateLookup.value_50076,
 DUTImmediateLookup.DUTImmediateLookup.guard_50076,
 DUTImmediateLookup.DUTImmediateLookup.value_50045,
 DUTImmediateLookup.DUTImmediateLookup.value_50077,
 DUTImmediateLookup.DUTImmediateLookup.guard_50077.
 rewrite Tag.
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50047(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
 change(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(low 64 word)))(zeros 64)))))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store)).
 rewrite(OperandForwardMux.operand_or_zero_left 64 _ (size_low 64 word)).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 repeat first [rewrite(OperandForwardMux.operand_or_zero_right 64 _ (size_low 64 word))|rewrite(low_low _ (leqnn 64))].
 have Keep:=low_size word. rewrite(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50047 _)in Keep.
 rewrite Keep /word DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn_value. reflexivity.
Qed.
Lemma sp_lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store)= 13 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
Proof.
 move=>Tag Compressed.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900. rewrite Compressed.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50010,
 DUTImmediateLookup.DUTImmediateLookup.value_50013,
 DUTImmediateLookup.DUTImmediateLookup.value_50014,
 DUTImmediateLookup.DUTImmediateLookup.value_50046,
 DUTImmediateLookup.DUTImmediateLookup.guard_50046,
 DUTImmediateLookup.DUTImmediateLookup.value_50015,
 DUTImmediateLookup.DUTImmediateLookup.value_50016,
 DUTImmediateLookup.DUTImmediateLookup.value_50048,
 DUTImmediateLookup.DUTImmediateLookup.guard_50048,
 DUTImmediateLookup.DUTImmediateLookup.value_50017,
 DUTImmediateLookup.DUTImmediateLookup.value_50018,
 DUTImmediateLookup.DUTImmediateLookup.value_50050,
 DUTImmediateLookup.DUTImmediateLookup.guard_50050,
 DUTImmediateLookup.DUTImmediateLookup.value_50019,
 DUTImmediateLookup.DUTImmediateLookup.value_50020,
 DUTImmediateLookup.DUTImmediateLookup.value_50052,
 DUTImmediateLookup.DUTImmediateLookup.guard_50052,
 DUTImmediateLookup.DUTImmediateLookup.value_50021,
 DUTImmediateLookup.DUTImmediateLookup.value_50022,
 DUTImmediateLookup.DUTImmediateLookup.value_50054,
 DUTImmediateLookup.DUTImmediateLookup.guard_50054,
 DUTImmediateLookup.DUTImmediateLookup.value_50023,
 DUTImmediateLookup.DUTImmediateLookup.value_50024,
 DUTImmediateLookup.DUTImmediateLookup.value_50056,
 DUTImmediateLookup.DUTImmediateLookup.guard_50056,
 DUTImmediateLookup.DUTImmediateLookup.value_50025,
 DUTImmediateLookup.DUTImmediateLookup.value_50026,
 DUTImmediateLookup.DUTImmediateLookup.value_50058,
 DUTImmediateLookup.DUTImmediateLookup.guard_50058,
 DUTImmediateLookup.DUTImmediateLookup.value_50027,
 DUTImmediateLookup.DUTImmediateLookup.value_50028,
 DUTImmediateLookup.DUTImmediateLookup.value_50060,
 DUTImmediateLookup.DUTImmediateLookup.guard_50060,
 DUTImmediateLookup.DUTImmediateLookup.value_50029,
 DUTImmediateLookup.DUTImmediateLookup.value_50030,
 DUTImmediateLookup.DUTImmediateLookup.value_50062,
 DUTImmediateLookup.DUTImmediateLookup.guard_50062,
 DUTImmediateLookup.DUTImmediateLookup.value_50031,
 DUTImmediateLookup.DUTImmediateLookup.value_50032,
 DUTImmediateLookup.DUTImmediateLookup.value_50064,
 DUTImmediateLookup.DUTImmediateLookup.guard_50064,
 DUTImmediateLookup.DUTImmediateLookup.value_50033,
 DUTImmediateLookup.DUTImmediateLookup.value_50034,
 DUTImmediateLookup.DUTImmediateLookup.value_50066,
 DUTImmediateLookup.DUTImmediateLookup.guard_50066,
 DUTImmediateLookup.DUTImmediateLookup.value_50035,
 DUTImmediateLookup.DUTImmediateLookup.value_50036,
 DUTImmediateLookup.DUTImmediateLookup.value_50068,
 DUTImmediateLookup.DUTImmediateLookup.guard_50068,
 DUTImmediateLookup.DUTImmediateLookup.value_50037,
 DUTImmediateLookup.DUTImmediateLookup.value_50038,
 DUTImmediateLookup.DUTImmediateLookup.value_50070,
 DUTImmediateLookup.DUTImmediateLookup.guard_50070,
 DUTImmediateLookup.DUTImmediateLookup.value_50039,
 DUTImmediateLookup.DUTImmediateLookup.value_50040,
 DUTImmediateLookup.DUTImmediateLookup.value_50072,
 DUTImmediateLookup.DUTImmediateLookup.guard_50072,
 DUTImmediateLookup.DUTImmediateLookup.value_50041,
 DUTImmediateLookup.DUTImmediateLookup.value_50042,
 DUTImmediateLookup.DUTImmediateLookup.value_50074,
 DUTImmediateLookup.DUTImmediateLookup.guard_50074,
 DUTImmediateLookup.DUTImmediateLookup.value_50043,
 DUTImmediateLookup.DUTImmediateLookup.value_50044,
 DUTImmediateLookup.DUTImmediateLookup.value_50076,
 DUTImmediateLookup.DUTImmediateLookup.guard_50076,
 DUTImmediateLookup.DUTImmediateLookup.value_50045,
 DUTImmediateLookup.DUTImmediateLookup.value_50077,
 DUTImmediateLookup.DUTImmediateLookup.guard_50077.
 rewrite Tag.
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50049(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
 change(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(low 64 word)))(zeros 64)))(zeros 64)))))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store)).
 rewrite(OperandForwardMux.operand_or_zero_left 64 _ (size_low 64 word)).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 repeat first [rewrite(OperandForwardMux.operand_or_zero_right 64 _ (size_low 64 word))|rewrite(low_low _ (leqnn 64))].
 have Keep:=low_size word. rewrite(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50049 _)in Keep.
 rewrite Keep /word DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp_value. reflexivity.
Qed.
Definition immediate op word:=match op with CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi4spn word|CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi16sp word end.
Theorem actual_immediate{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=immediate op(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern. have Guard:=CStackImmediateSourceTags.CStackImmediateSourceTags.class_pattern op _ Pattern.
 have Bound:CStackImmediateSourceTags.CStackImmediateSourceTags.row op<33 by destruct op.
 have Tag:=DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate _ _ Bound Guard.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 have Decode:=DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Tag in Decode.
 have Plain:=CStackImmediateRawSourceFields.CStackImmediateRawSourceFields.compressed view op Pattern.
 destruct op;[exact(spn_lookup _ Decode Plain)|exact(sp_lookup _ Decode Plain)].
Qed.
End CStackImmediateLookup.
