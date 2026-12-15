From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require ReferenceRFStandardSourceLeaves DUTBitwiseImmediateI LUIInstructionClassDecode ADDFunctionFaultClear CSRRegisterSourceKindWord DecoderMaskProjection DUTDecodedInstructionSources.
Module LUISelectedSourceFields.



Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pattern_fit word:NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.pattern(LoCircuit.LoCircuit.fit(Fuint 64)word)<->NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.pattern word.
Proof.
 unfold NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.pattern. rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 rewrite(low_low _ (leqnn 64)). reflexivity.
Qed.
Lemma pattern_low2 word:NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.pattern word ->low 2 word=[::true;true].
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 2)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:2<=64))
 (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 word NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.mask Logic.eq_refl) in Low.
 change([::true;true]=low 2 word)in Low. exact(Logic.eq_sym Low).
Qed.
Lemma noncompressed second store:NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.pattern(Store.acc(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction second)store) ->NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store=false.
Proof.
 move=>Pattern. rewrite /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2(pattern_low2 _ Pattern). reflexivity.
Qed.
Lemma normal_u_lookup second store :
 DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store=6 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store=false ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded second store=
 DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
Proof.
 intros Tag Plain.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900. rewrite Plain.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50009,DUTImmediateLookup.DUTImmediateLookup.value_50012,
 DUTImmediateLookup.DUTImmediateLookup.value_50192,DUTImmediateLookup.DUTImmediateLookup.value_50194,DUTImmediateLookup.DUTImmediateLookup.value_50196,DUTImmediateLookup.DUTImmediateLookup.value_50198,
 DUTImmediateLookup.DUTImmediateLookup.value_50200,DUTImmediateLookup.DUTImmediateLookup.value_50199,DUTImmediateLookup.DUTImmediateLookup.value_50197,DUTImmediateLookup.DUTImmediateLookup.value_50195,DUTImmediateLookup.DUTImmediateLookup.value_50193,DUTImmediateLookup.DUTImmediateLookup.value_50191,
 DUTImmediateLookup.DUTImmediateLookup.guard_50212,DUTImmediateLookup.DUTImmediateLookup.guard_50210,DUTImmediateLookup.DUTImmediateLookup.guard_50208,DUTImmediateLookup.DUTImmediateLookup.guard_50206,DUTImmediateLookup.DUTImmediateLookup.guard_50204,DUTImmediateLookup.DUTImmediateLookup.guard_50202.
 rewrite Tag.
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50203(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
 change (LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(zeros 64)))(zeros 64)))(zeros 64)))(low 64 word)))(zeros 64)))))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
 have Z:low 64(zeros 64)=zeros 64 by vm_compute.
 have Left:forall word,LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(low 64 word))=low 64 word.
 { move=>w. rewrite(OperandForwardMux.operand_or_zero_left 64 _ (size_low 64 w))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(low_low _ (leqnn 64)). }
 have Both:LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(zeros 64))=zeros 64 by vm_compute.
 rewrite !Both Left !DUTBitwiseImmediateI.DUTBitwiseImmediateI.fit_or_zero_low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 have Keep:=low_size word. have Size:size word=64:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50203 _.
 rewrite Size in Keep. rewrite Keep /word DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u_value. reflexivity.
Qed.
Theorem actual_source_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)second:
 NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.pattern(Store.acc(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction second)(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc(ADDFunctionFaultClear.ADDFunctionFaultClear.function_id second)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 ->
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 second(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5 /\
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 second(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>Pattern Function.
 have Clear:=ADDFunctionFaultClear.ADDFunctionFaultClear.selected_add_fault_clear view second Function.
 have Class:=NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.actual_class view second Pattern Clear.
 have PC:SourceKindTableSemantics.SourceKindTableSemantics.pc_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag second(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Class.
 have Imm:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag second(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Class.
 unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1,NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2. rewrite PC Imm. split;vm_compute;reflexivity.
Qed.
Theorem actual_immediate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)second:
 NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.pattern(Store.acc(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction second)(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc(ADDFunctionFaultClear.ADDFunctionFaultClear.function_id second)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 ->
 Store.acc(if second then 2891%num else 3333%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern Function.
 have Clear:=ADDFunctionFaultClear.ADDFunctionFaultClear.selected_add_fault_clear view second Function.
 have Class:=NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.actual_class view second Pattern Clear.
 have Plain:=noncompressed second _ Pattern.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view second).
 apply normal_u_lookup;last exact Plain. exact Class.
Qed.
Lemma pattern_opcode word:NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.pattern word ->extract 6 0(MscratchInstructionFields.MscratchInstructionFields.checker_expression word)=from_nat 7 55.
Proof.
 move=>/eqP Pattern. have Low:=f_equal(low 7)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:7<=64))(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 7 word NutProof.LUIInstructionClassDecode.LUIInstructionClassDecode.mask Logic.eq_refl)in Low.
 rewrite MscratchInstructionFields.MscratchInstructionFields.same_token_field;last reflexivity.
 rewrite ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:7<=64)). exact(Logic.eq_sym Low).
Qed.
Print Assumptions actual_source_fields.
Print Assumptions actual_immediate.
End LUISelectedSourceFields.
