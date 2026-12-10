From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRVCImmediateBitPatterns RVCFamilyGuards.
Module DUTRVCImmediateInterpretation.
Definition tag row := nth 16 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.tags row.
Definition decode word := foldr (fun row rest=>if RVCInstructionPatterns.RVCInstructionPatterns.matches row word then tag row else rest) 16 (iota 0 33).
Lemma decode_interpretation word :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false word=decode word.
Proof.
 unfold DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode,DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.pairs,
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.tags,DUTRVCMaskConditions.DUTRVCMaskConditions.entries,DUTRVCMaskConditions.DUTRVCMaskConditions.entries0,decode,tag.
 cbn [zip foldr iota RVCInstructionPatterns.RVCInstructionPatterns.at_pattern RVCInstructionPatterns.RVCInstructionPatterns.patterns nth].
 unfold DUTRVCMaskConditions.DUTRVCMaskConditions.matches,RVCInstructionPatterns.RVCInstructionPatterns.matches.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
Qed.
Lemma selected_prefix word prefix row suffix :
 all (fun prior=>~~RVCInstructionPatterns.RVCInstructionPatterns.matches prior word) prefix ->
 RVCInstructionPatterns.RVCInstructionPatterns.matches row word ->
 foldr (fun row rest=>if RVCInstructionPatterns.RVCInstructionPatterns.matches row word then tag row else rest) 16 (prefix++row::suffix)=tag row.
Proof.
 elim:prefix=>[|prior prefix IH].
 - move=> _ Match. by rewrite /= Match.
 - move=> /andP[NoMatch Rest] Match. simpl.
   have False:RVCInstructionPatterns.RVCInstructionPatterns.matches prior word=false:=negbTE NoMatch.
   rewrite False. exact (IH Rest Match).
Qed.
Theorem class_selects_immediate row word : row<33 ->
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard row word -> decode word=tag row.
Proof.
 intros Row Guard. unfold decode.
 rewrite (RVCInstructionPatterns.RVCInstructionPatterns.index_split row Row). apply selected_prefix.
 - apply/allP. intros prior Member. move:Member. rewrite mem_iota add0n. move=> /andP[_ Prior].
   apply (RVCInstructionPatterns.RVCInstructionPatterns.earlier_false row prior word Row); [exact Prior|exact Guard].
 - move/andP:Guard=>[Match _]. exact Match.
Qed.
Theorem actual_family_immediate_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second family :
 RVCFamilyGuards.RVCFamilyGuards.guard family (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.tag_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5 (tag (RVCFamilyGuards.RVCFamilyGuards.row family)).
Proof.
 intro Guard.
 rewrite (DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view second) decode_interpretation.
 rewrite (class_selects_immediate _ _ (RVCFamilyGuards.RVCFamilyGuards.row_bound family) (RVCFamilyGuards.RVCFamilyGuards.guard_implies_class family _ Guard)). reflexivity.
Qed.
Print Assumptions decode_interpretation.
Print Assumptions class_selects_immediate.
Print Assumptions actual_family_immediate_tag.
End DUTRVCImmediateInterpretation.
