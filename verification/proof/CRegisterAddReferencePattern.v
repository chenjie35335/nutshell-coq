From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require CRegisterAddReferenceFactors ReferenceInstructionNormalization DUTBitwiseFunctionSelection DecoderMaskProjection ReferenceRFStandardSourceLeaves.
Module CRegisterAddReferencePattern.







Lemma row_member op:List.In(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct op.
 - unfold NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row,NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 43 right;left;reflexivity.
 - unfold NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row,NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 42 right;left;reflexivity.
Qed.
Lemma compare_identity op:NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)=NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.compare op.
Proof. destruct op;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma rs_field_value op:Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.rs_field op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 6 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct op.
 - rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40473%num 14936%num 6 2(186,121)Logic.eq_refl Logic.eq_refl). reflexivity.
 - rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40480%num 14936%num 6 2(186,110)Logic.eq_refl Logic.eq_refl). reflexivity.
Qed.
Lemma rs_field_type op:TE.vtyp(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.rs_field op)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof. destruct op.
 - have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,121)40473%num _ Logic.eq_refl Logic.eq_refl.
   have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl. exact T.
 - have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,110)40480%num _ Logic.eq_refl Logic.eq_refl.
   have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl. exact T.
Qed.
Lemma rs_compare_equation op:
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.rs_compare op)(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.rs_field op))(@Econst VarOrder.T(Fuint 1)[::false])).
Proof. destruct op.
 - exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,122)40471%num _ Logic.eq_refl Logic.eq_refl).
 - exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(186,111)40478%num _ Logic.eq_refl Logic.eq_refl).
Qed.
Theorem selected_rs_nonzero op:
 is_zero(Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 extract 6 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=zeros 5.
Proof.
 move=>Selected. have[_[_ Active]]:=NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.selected_factors view op Selected.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (rs_compare_equation op)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite rs_field_type NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 apply/negP. move/eqP=>Zero.
 have Field:Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.rs_field op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5 by rewrite rs_field_value Zero.
 rewrite Field in Value.
 change(Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.rs_compare op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Value.
 rewrite Value in Active. discriminate Active.
Qed.
Theorem active_instruction op:
 is_zero(Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Selected. have[Compare _]:=NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.selected_factors view op Selected. rewrite -(compare_identity op)in Compare.
 have Match:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)view(row_member op)Compare.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
Qed.
End Actual.
Lemma from_low_match op word:
 andB(low 32 word)(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op))=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op) ->extract 6 2 word!=zeros 5 ->NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op word.
Proof.
 move=>Match NZ.
 have Mask:RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.row op))=zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op))by destruct op;reflexivity.
 have Literal:RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.row op))=zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op))by destruct op;reflexivity.
 have Width:size(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op))=32 by destruct op;reflexivity.
 have Pure:RVCInstructionPatterns.RVCInstructionPatterns.matches(NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.row op)word=true.
 { unfold RVCInstructionPatterns.RVCInstructionPatterns.matches. apply/eqP.
   rewrite Mask Literal DecoderMaskProjection.DecoderMaskProjection.low_andB.
   have Total:size(zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)))=64 by rewrite size_zext Width.
   have Keep:low 64(zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)))=zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)) by rewrite -{1}Total low_size.
   rewrite Keep(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op))Width)Match. reflexivity. }
 unfold NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern,RVCInstructionPatterns.RVCInstructionPatterns.class_guard. rewrite Pure.
 destruct op;exact NZ.
Qed.
Theorem selected_raw_pattern {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.CRegisterAddSourceTags.CRegisterAddSourceTags.pattern op(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected. have[Compare _]:=NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.selected_factors view op Selected. rewrite -(compare_identity op)in Compare.
 have Match:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)view(row_member op)Compare.
 have NZ:=selected_rs_nonzero view op Selected. have[_ Decode]:=active_instruction view op Selected.
 rewrite Decode in Match,NZ. exact(from_low_match op _ Match NZ).
Qed.
End CRegisterAddReferencePattern.
