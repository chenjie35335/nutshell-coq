From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CBasicImmediateSelection DUTCAndiImmediate DUTImmediatePayloadFormats.
Module CBasicImmediateLookup.


Definition immediate op word:=match op with NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CADDI=>NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi word|NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CLI=>NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li word|NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CLUI=>NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui word end.
Local Opaque LoCircuit.LoCircuit.fit.
Lemma caddi_lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store)= 12 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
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
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50051(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
 change(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(low 64 word)))(zeros 64)))(zeros 64)))(zeros 64)))))=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store)).
 rewrite(OperandForwardMux.operand_or_zero_left 64 _ (size_low 64 word)).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 repeat first [rewrite(OperandForwardMux.operand_or_zero_right 64 _ (size_low 64 word))|rewrite(low_low _ (leqnn 64))].
 have Keep:=low_size word. rewrite(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50051 _)in Keep.
 rewrite Keep /word NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_addi_value. reflexivity.
Qed.
Lemma clui_lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store)= 11 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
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
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50053(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
 change(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(low 64 word)))(zeros 64)))(zeros 64)))(zeros 64)))(zeros 64)))))=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store)).
 rewrite(OperandForwardMux.operand_or_zero_left 64 _ (size_low 64 word)).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 repeat first [rewrite(OperandForwardMux.operand_or_zero_right 64 _ (size_low 64 word))|rewrite(low_low _ (leqnn 64))].
 have Keep:=low_size word. rewrite(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50053 _)in Keep.
 rewrite Keep /word NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui_value. reflexivity.
Qed.
Theorem selected_lookup op store:
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store)=NutProof.CBasicImmediateSelection.CBasicImmediateSelection.tag op ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=immediate op(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
Proof.
 destruct op;[exact(caddi_lookup store)|exact(DUTCAndiImmediate.DUTCAndiImmediate.selected_lookup store)|exact(clui_lookup store)].
Qed.
Theorem actual_immediate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=immediate op(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Guard.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 exact(selected_lookup op _ (NutProof.CBasicImmediateSelection.CBasicImmediateSelection.selected_tag op _ Guard)(NutProof.CBasicImmediateSelection.CBasicImmediateSelection.compressed view op Guard)).
Qed.
End CBasicImmediateLookup.
