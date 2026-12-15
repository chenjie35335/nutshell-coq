From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CBasicImmediateLookup DUTImmediatePayloadFormats.
Module CControlImmediateLookup.

Local Opaque LoCircuit.LoCircuit.fit.
Lemma jump_lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store)= 8 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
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
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 repeat first [rewrite (low_low _ (leqnn 64)) | rewrite (OperandForwardMux.operand_or_zero_left 64 _ (size_low 64 _)) | rewrite (OperandForwardMux.operand_or_zero_right 64 _ (size_low 64 _))].
 have Keep:=low_size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50059(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store)).
 rewrite (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50059 _) in Keep.
 rewrite Keep DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j_value. reflexivity.
Qed.
Print Assumptions jump_lookup.
Lemma branch_lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store)= 9 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store).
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
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 repeat first [rewrite (low_low _ (leqnn 64)) | rewrite (OperandForwardMux.operand_or_zero_left 64 _ (size_low 64 _)) | rewrite (OperandForwardMux.operand_or_zero_right 64 _ (size_low 64 _))].
 have Keep:=low_size (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50057(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word false store)).
 rewrite (DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50057 _) in Keep.
 rewrite Keep DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b_value. reflexivity.
Qed.
Print Assumptions branch_lookup.
End CControlImmediateLookup.
