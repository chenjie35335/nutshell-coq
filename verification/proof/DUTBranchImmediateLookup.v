From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseSourceKinds DUTRawDecodedImmediate DUTImmediatePayloadFormats DecoderMaskProjection.
From NutProof Require DUTBranchSelectedOperands BranchInstruction.
Module DUTBranchImmediateLookup.





Lemma normal_b_lookup second store :
 DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class second store= 1 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store=false ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded second store=
 DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_b(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
Proof.
 intros Tag Plain.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900. rewrite Plain.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50009,DUTImmediateLookup.DUTImmediateLookup.value_50012,
 DUTImmediateLookup.DUTImmediateLookup.value_50192,DUTImmediateLookup.DUTImmediateLookup.value_50194,DUTImmediateLookup.DUTImmediateLookup.value_50196,DUTImmediateLookup.DUTImmediateLookup.value_50198,
 DUTImmediateLookup.DUTImmediateLookup.value_50200,DUTImmediateLookup.DUTImmediateLookup.value_50199,DUTImmediateLookup.DUTImmediateLookup.value_50197,DUTImmediateLookup.DUTImmediateLookup.value_50195,DUTImmediateLookup.DUTImmediateLookup.value_50193,DUTImmediateLookup.DUTImmediateLookup.value_50191,
 DUTImmediateLookup.DUTImmediateLookup.guard_50212,DUTImmediateLookup.DUTImmediateLookup.guard_50210,DUTImmediateLookup.DUTImmediateLookup.guard_50208,DUTImmediateLookup.DUTImmediateLookup.guard_50206,DUTImmediateLookup.DUTImmediateLookup.guard_50204,DUTImmediateLookup.DUTImmediateLookup.guard_50202.
 rewrite Tag.
 set word:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.word_50205(DUTImmediatePayloadFields.DUTImmediatePayloadFields.instruction_word second store).
 cbn[OperandForwardMux.operand_mask64].
 repeat first [rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low |
 rewrite(low_low _ (leqnn 64)) | rewrite low_zeros |
 rewrite(OperandForwardMux.operand_or_zero_left 64 _ (size_low _ _)) |
 rewrite(OperandForwardMux.operand_or_zero_right 64 _ (size_low _ _)) |
 rewrite(OperandForwardMux.operand_or_zero_left 64 _ (size_zeros _))].
 have Keep:=low_size word. have Size:size word=64:=DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50205 _.
 rewrite Size in Keep. rewrite Keep /word DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_b_value. reflexivity.
Qed.
Theorem actual_immediate {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n:
 n<6 ->BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 Store.acc 3333%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_b(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Pattern Unit.
 have Class:=NutProof.DUTBranchSelectedOperands.DUTBranchSelectedOperands.actual_class view n Bound Pattern Unit.
 have RawPattern:BranchInstruction.BranchInstruction.branch_pattern n(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view). exact(proj2(NutProof.DUTBranchSelectedOperands.DUTBranchSelectedOperands.pattern_fit n _)Pattern). }
 have Plain:NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { rewrite /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2(NutProof.DUTBranchSelectedOperands.DUTBranchSelectedOperands.pattern_low2 n _ Bound RawPattern). reflexivity. }
 rewrite(DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate view false).
 exact(normal_b_lookup false _ Class Plain).
Qed.
Print Assumptions actual_immediate.
End DUTBranchImmediateLookup.
