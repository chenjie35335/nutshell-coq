From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CEBreakCaptureDecode DUTCAndiImmediate DUTImmediatePayloadFormats DUTRVCImmediateInterpretation CSRRegisterSourceKindWord DUTRawSourceKinds DUTClassBitPatternTags DUTDecodedInstructionSources.
Module CEBreakCaptureValues.
Lemma class_pattern word:
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 word ->
 CEBreakCaptureDecode.CEBreakCaptureDecode.pattern CEBreakCaptureDecode.CEBreakCaptureDecode.O.CEBREAK word.
Proof. move=>/andP[Match _]. apply/andP;split;last reflexivity. exact Match. Qed.
Lemma break_lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store)= 15 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=from_N 64 1.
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
 reflexivity.
Qed.
Theorem actual_capture0{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 (Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_N 64 1.
Proof.
 move=>Guard. have Pattern:=class_pattern _ Guard.
 have[_[_ Class]]:=CEBreakCaptureDecode.CEBreakCaptureDecode.base_fields view CEBreakCaptureDecode.CEBreakCaptureDecode.O.CEBREAK Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Class in Equation. have Tags:=f_equal to_nat Equation.
 have Bound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite(@to_nat_from_nat_bounded 4 4 Logic.eq_refl)(@to_nat_from_nat_bounded 4 _ Bound)in Tags.
 have[_ Kind]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Kind. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag,DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Kind. rewrite -Tags in Kind.
 have K:Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { case:(is_zero _)in Kind;exact Kind. }
 split;first exact K.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 have GuardRaw:=Guard.
 have Tag:=DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate 28 _ Logic.eq_refl GuardRaw.
 have Decode:=DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Tag in Decode.
 apply break_lookup;first exact Decode.
 unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed,DUTRawRegisterSource.DUTRawRegisterSource.instruction_word.
 rewrite CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2.
 have Low:=f_equal(low 2)(elimT eqP (proj1(elimT andP GuardRaw))).
 rewrite(low_low _ (Logic.eq_refl true:2<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Low.
 change(from_N 2 2=andB(low 2(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ones 2))in Low.
 have And:=andB1(low 2(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite size_low in And. rewrite And in Low.
 rewrite -Low. reflexivity.
Qed.
End CEBreakCaptureValues.
