From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseImmediateI DUTMemoryZeroStoreOperandDecode DUTMemoryZeroWriteOperandDecode DUTRawDecodedImmediate DUTImmediatePayloadFormats MemoryZeroStoreInstruction.
Module DUTMemoryStoreDecodedFields.
Local Opaque LoCircuit.LoCircuit.fit.
Lemma fit_zero_or_low word:LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(low 64 word))=low 64 word.
Proof. rewrite(OperandForwardMux.operand_or_zero_left 64 _(size_low 64 word)) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(low_low _ (leqnn 64)). Qed.
Lemma normal_s_lookup second store :
 DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store= 2 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store=false ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded second store=
 DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
Proof.
 intros Tag Plain.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900. rewrite Plain.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50009,DUTImmediateLookup.DUTImmediateLookup.value_50012,
 DUTImmediateLookup.DUTImmediateLookup.value_50192,DUTImmediateLookup.DUTImmediateLookup.value_50194,DUTImmediateLookup.DUTImmediateLookup.value_50196,DUTImmediateLookup.DUTImmediateLookup.value_50198,
 DUTImmediateLookup.DUTImmediateLookup.value_50200,DUTImmediateLookup.DUTImmediateLookup.value_50199,DUTImmediateLookup.DUTImmediateLookup.value_50197,DUTImmediateLookup.DUTImmediateLookup.value_50195,DUTImmediateLookup.DUTImmediateLookup.value_50193,DUTImmediateLookup.DUTImmediateLookup.value_50191,
 DUTImmediateLookup.DUTImmediateLookup.guard_50212,DUTImmediateLookup.DUTImmediateLookup.guard_50210,DUTImmediateLookup.DUTImmediateLookup.guard_50208,DUTImmediateLookup.DUTImmediateLookup.guard_50206,DUTImmediateLookup.DUTImmediateLookup.guard_50204,DUTImmediateLookup.DUTImmediateLookup.guard_50202.
 rewrite Tag.
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50209(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
 change (LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(low 64 word)))(zeros 64)))(zeros 64)))(zeros 64)))(zeros 64)))))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
 rewrite fit_zero_or_low !DUTBitwiseImmediateI.DUTBitwiseImmediateI.fit_or_zero_low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 have Keep:=low_size word. have Size:size word= 64:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50209 _.
 rewrite Size in Keep. rewrite Keep /word DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s_value. reflexivity.
Qed.
Theorem actual_store_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)size:
 size<4 ->MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern size(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 DUTRawSourceKinds.DUTRawSourceKinds.kind1 false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false /\
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 false(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 3333%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Pattern FU.
 have Clear:=DUTMemoryZeroWriteOperandDecode.DUTMemoryZeroWriteOperandDecode.lsu_input_no_fault view FU.
 have Decoded:=DUTMemoryZeroStoreOperandDecode.DUTMemoryZeroStoreOperandDecode.store_decoded_class view size Bound Pattern.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Equation.
 rewrite Decoded in Equation.
 have ClassBound:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have Tags:=f_equal to_nat Equation. rewrite(@to_nat_from_nat_bounded 4 _ ClassBound)in Tags.
 have Decode:DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by symmetry;exact Tags.
 have Tag:DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class false(ActualRegisterLane.ActualRegisterLane.lane_store view)= 2.
 { unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class,DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id,DUTRawRegisterSource.DUTRawRegisterSource.instruction. by rewrite Clear Decode. }
 have Low:low 2(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
 { rewrite -(low_low _ (erefl true:2<= 32))(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low view)(low_low _ (erefl true:2<= 32)). exact(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.normal_low_two size _ Bound Pattern). }
 have Plain:DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed. rewrite -(@low_as_extract 2 _ (erefl true:0<2))Low eqxx. reflexivity. }
 split.
 - unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1,DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag. rewrite Tag. by rewrite andbF.
 - split.
   + unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1,DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag. rewrite Tag Plain. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _(size_extract 19 15 _)).
   + rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false)(normal_s_lookup false _ Tag Plain). reflexivity.
Qed.
Print Assumptions actual_store_fields.
End DUTMemoryStoreDecodedFields.
