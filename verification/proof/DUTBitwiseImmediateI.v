From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseSourceKinds DUTRawDecodedImmediate DUTImmediatePayloadFormats DecoderMaskProjection.
Module DUTBitwiseImmediateI.
Local Opaque LoCircuit.LoCircuit.fit.
Lemma fit_or_zero_low word : LoCircuit.LoCircuit.fit(Fuint 64)(orB(low 64 word)(zeros 64))=low 64 word.
Proof.
 rewrite (OperandForwardMux.operand_or_zero_right 64 _ (size_low 64 word)) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 exact(low_low _ (leqnn 64)).
Qed.
Lemma normal_i_lookup second store :
 DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store=4 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store=false ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded second store=
 DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
Proof.
 intros Tag Plain.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900. rewrite Plain.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50009,DUTImmediateLookup.DUTImmediateLookup.value_50012,
 DUTImmediateLookup.DUTImmediateLookup.value_50192,DUTImmediateLookup.DUTImmediateLookup.value_50194,DUTImmediateLookup.DUTImmediateLookup.value_50196,DUTImmediateLookup.DUTImmediateLookup.value_50198,
 DUTImmediateLookup.DUTImmediateLookup.value_50200,DUTImmediateLookup.DUTImmediateLookup.value_50199,DUTImmediateLookup.DUTImmediateLookup.value_50197,DUTImmediateLookup.DUTImmediateLookup.value_50195,DUTImmediateLookup.DUTImmediateLookup.value_50193,DUTImmediateLookup.DUTImmediateLookup.value_50191,
 DUTImmediateLookup.DUTImmediateLookup.guard_50212,DUTImmediateLookup.DUTImmediateLookup.guard_50210,DUTImmediateLookup.DUTImmediateLookup.guard_50208,DUTImmediateLookup.DUTImmediateLookup.guard_50206,DUTImmediateLookup.DUTImmediateLookup.guard_50204,DUTImmediateLookup.DUTImmediateLookup.guard_50202.
 rewrite Tag.
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50211(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
 change (LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(low 64 word)(zeros 64)))(zeros 64)))(zeros 64)))(zeros 64)))(zeros 64)))))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
 rewrite !fit_or_zero_low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 have Keep:=low_size word. have Size:size word=64:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50211 _.
 rewrite Size in Keep. rewrite Keep /word DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i_value. reflexivity.
Qed.
Lemma source_word_low {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 32(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 32(Store.acc(48390%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite MscratchInstructionFields.MscratchInstructionFields.checker_expression_low (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view).
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 64 _) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite (low_low _ (erefl true : 32<=64))(low_low _ (leqnn 32)). reflexivity.
Qed.
Lemma pattern_bits f : ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 low 2(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.mask32(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f))=ones 2 /\
 low 2(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.literal32(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f))=[::true;true].
Proof. destruct f;cbn[ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary];intros;try discriminate;split;reflexivity. Qed.
Theorem actual_i_immediate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f=true ->
 DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(3333%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 sext 52(extract 31 20(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 intros Ordinary Immediate Pattern Normal.
 have Tag:=DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.actual_tag view f Ordinary Pattern. rewrite Normal in Tag.
 have Class:DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.class_tag f=4.
 { destruct f;cbn in Ordinary,Immediate;try discriminate;reflexivity. }
 rewrite Class in Tag.
 have [Mask Literal]:=pattern_bits f Ordinary.
 have Bits:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2 _ _ _ Mask Pattern.
 rewrite (low_low _ (erefl true:2<=32))Literal in Bits.
 have WordBits:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
 { rewrite -(low_low _ (erefl true:2<=32))(source_word_low view)(low_low _ (erefl true:2<=32)). exact Bits. }
 have Plain:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed.
   have Extract:extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) by symmetry;exact (@low_as_extract 2 _ (erefl true:0<2)).
   rewrite Extract WordBits eqxx. reflexivity. }
 rewrite (DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false)(normal_i_lookup false _ Tag Plain). reflexivity.
Qed.
Print Assumptions actual_i_immediate.
End DUTBitwiseImmediateI.
