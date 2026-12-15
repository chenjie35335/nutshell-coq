From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseImmediateI JALInstructionClasses JALCaptureFunctionFields JALPatternBits DUTDecodedInstructionSources DUTRawDecodedImmediate.
Module JALSelectedImmediate.






Lemma normal_j_lookup second store :
 DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store=7 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store=false ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded second store=
 DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
Proof.
 intros Tag Plain.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900. rewrite Plain.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50009,DUTImmediateLookup.DUTImmediateLookup.value_50012,
 DUTImmediateLookup.DUTImmediateLookup.value_50192,DUTImmediateLookup.DUTImmediateLookup.value_50194,DUTImmediateLookup.DUTImmediateLookup.value_50196,DUTImmediateLookup.DUTImmediateLookup.value_50198,
 DUTImmediateLookup.DUTImmediateLookup.value_50200,DUTImmediateLookup.DUTImmediateLookup.value_50199,DUTImmediateLookup.DUTImmediateLookup.value_50197,DUTImmediateLookup.DUTImmediateLookup.value_50195,DUTImmediateLookup.DUTImmediateLookup.value_50193,DUTImmediateLookup.DUTImmediateLookup.value_50191,
 DUTImmediateLookup.DUTImmediateLookup.guard_50212,DUTImmediateLookup.DUTImmediateLookup.guard_50210,DUTImmediateLookup.DUTImmediateLookup.guard_50208,DUTImmediateLookup.DUTImmediateLookup.guard_50206,DUTImmediateLookup.DUTImmediateLookup.guard_50204,DUTImmediateLookup.DUTImmediateLookup.guard_50202.
 rewrite Tag.
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50201(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
 change (LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(zeros 64)))(zeros 64)))(zeros 64)))(zeros 64)))(low 64 word)))))=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store)).
 have Z:low 64(zeros 64)=zeros 64 by vm_compute.
 have Left:forall word,LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(low 64 word))=low 64 word.
 { move=>w. rewrite(OperandForwardMux.operand_or_zero_left 64 _ (size_low 64 w))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(low_low _ (leqnn 64)). }
 have Both:LoCircuit.LoCircuit.fit(Fuint 64)(orB(zeros 64)(zeros 64))=zeros 64 by vm_compute.
 rewrite !Both Left !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 have Keep:=low_size word. have Size:size word=64:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50201 _.
 rewrite Size in Keep. rewrite Keep /word DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j_value. reflexivity.
Qed.
Theorem actual_immediate {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.JALInstructionClasses.JALInstructionClasses.pattern(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 Store.acc 3333%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_j(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern Unit.
 have[Clear _]:=JALCaptureFunctionFields.JALCaptureFunctionFields.fitted_input_fu_zero_branch_bit view Pattern Unit.
 have Class:=NutProof.JALInstructionClasses.JALInstructionClasses.actual_class view false Pattern Clear.
 have Plain:=JALPatternBits.JALPatternBits.noncompressed false _ Pattern.
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 apply normal_j_lookup;[exact Class|exact Plain].
Qed.
Print Assumptions actual_immediate.
End JALSelectedImmediate.
