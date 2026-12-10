From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRVCBitPatternTags RVCInstructionPatterns.
Module DUTRVCPatternInterpretation.
Lemma decode_interpretation right word :
 DUTRVCBitPatternTags.DUTRVCBitPatternTags.decode false right word=RVCInstructionPatterns.RVCInstructionPatterns.decode right word.
Proof.
 destruct right;
 unfold DUTRVCBitPatternTags.DUTRVCBitPatternTags.decode,DUTRVCBitPatternTags.DUTRVCBitPatternTags.pairs,DUTRVCBitPatternTags.DUTRVCBitPatternTags.tags,DUTRVCBitPatternTags.DUTRVCBitPatternTags.tags0,DUTRVCBitPatternTags.DUTRVCBitPatternTags.tags1,
 DUTRVCMaskConditions.DUTRVCMaskConditions.entries,DUTRVCMaskConditions.DUTRVCMaskConditions.entries0,
 RVCInstructionPatterns.RVCInstructionPatterns.decode;
 cbn [zip foldr iota RVCInstructionPatterns.RVCInstructionPatterns.at_pattern RVCInstructionPatterns.RVCInstructionPatterns.patterns nth];
 unfold DUTRVCMaskConditions.DUTRVCMaskConditions.matches,RVCInstructionPatterns.RVCInstructionPatterns.matches,RVCInstructionPatterns.RVCInstructionPatterns.tag;
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low; reflexivity.
Qed.
Theorem actual_class_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second right row :
 row<33 -> RVCInstructionPatterns.RVCInstructionPatterns.class_guard row (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc (DUTRVCBitPatternTags.DUTRVCBitPatternTags.tag_id second right) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 from_nat (if right then 3 else 4) (RVCInstructionPatterns.RVCInstructionPatterns.tag right row).
Proof.
 intros Row Guard. rewrite (DUTRVCBitPatternTags.DUTRVCBitPatternTags.actual_instruction_tag view second right) decode_interpretation (RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag row _ right Row Guard). reflexivity.
Qed.
Print Assumptions decode_interpretation.
Print Assumptions actual_class_tag.
End DUTRVCPatternInterpretation.
