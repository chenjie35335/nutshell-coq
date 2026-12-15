From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CompressedMemoryDecodeSelection CompressedMemoryImmediateLookup DUTRawRegisterSource CSRRegisterSourceKindWord DecoderMaskProjection DUTRVCImmediateInterpretation DUTRawDecodedImmediate DUTImmediatePayloadFormats DUTRVCImmediateBitPatterns.
Module CompressedMemoryImmediateFields.
Definition immediate op word:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw word|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld word|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp word|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp word|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw word|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd word|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSWSP=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp word|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSDSP=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp word end.
Lemma immediate_size op word:size(immediate op word)=64.
Proof. destruct op;unfold immediate.
 - rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lw_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50063 word).
 - rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50061 word).
 - rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lwsp_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50075 word).
 - rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50073 word).
 - rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50067 word).
 - rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50065 word).
 - rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50071 word).
 - rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50069 word).
Qed.
Lemma low_two op word:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op word ->low 2 word=low 2(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.literal op).
Proof.
 move=>Match. have Low:=f_equal(low 2)(elimT eqP Match).
 have Mask:low 2(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.mask op)=ones 2 by destruct op;reflexivity.
 rewrite(low_low _(Logic.eq_refl true:2<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB Mask in Low.
 have And:=andB1(low 2 word). rewrite size_low in And. rewrite And in Low. exact(Logic.eq_sym Low).
Qed.
Theorem compressed {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof.
 move=>Pattern. rewrite /DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /DUTRawRegisterSource.DUTRawRegisterSource.instruction(low_two op _ Pattern).
 destruct op;reflexivity.
Qed.
Lemma selected_tag op word:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op word ->DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false word=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.immediate_tag op.
Proof.
 move=>Pattern. rewrite DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation
 (DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate _ _(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row_bound op)(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.class_guard op _ Pattern)). destruct op;reflexivity.
Qed.
Theorem actual_immediate {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=immediate op(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern. have Tag:=selected_tag op _ Pattern. have Plain:=compressed view op Pattern.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 destruct op.
 - exact(CompressedMemoryImmediateLookup.CompressedMemoryImmediateLookup.rvc_lw_lookup _ Tag Plain).
 - exact(CompressedMemoryImmediateLookup.CompressedMemoryImmediateLookup.rvc_ld_lookup _ Tag Plain).
 - exact(CompressedMemoryImmediateLookup.CompressedMemoryImmediateLookup.rvc_lwsp_lookup _ Tag Plain).
 - exact(CompressedMemoryImmediateLookup.CompressedMemoryImmediateLookup.rvc_ldsp_lookup _ Tag Plain).
 - exact(CompressedMemoryImmediateLookup.CompressedMemoryImmediateLookup.rvc_sw_lookup _ Tag Plain).
 - exact(CompressedMemoryImmediateLookup.CompressedMemoryImmediateLookup.rvc_sd_lookup _ Tag Plain).
 - exact(CompressedMemoryImmediateLookup.CompressedMemoryImmediateLookup.rvc_swsp_lookup _ Tag Plain).
 - exact(CompressedMemoryImmediateLookup.CompressedMemoryImmediateLookup.rvc_sdsp_lookup _ Tag Plain).
Qed.
Print Assumptions actual_immediate.
End CompressedMemoryImmediateFields.
