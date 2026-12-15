From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require CRegisterAddReferencePattern ActualBooleanAndFactors BooleanNodeZero DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module CRegisterAddReferenceExclusion.









Definition check op r := (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op) ||
 ((andB(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op))(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)!=andB(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 r)(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op))) ||
 ((low 7(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)==ones 7)&&(low 7(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 r)==from_nat 7 2))).
Lemma certificate op:all(check op)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma compare_active r:List.In r NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Member Active. case Shape:(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.and_other r)=>[other|].
 - have Pending:List.In(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements r).
   { unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement in Pending. rewrite Shape in Pending.
   have Equation:=NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member Pending.
   have TL:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type r view(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)Member(or_introl Logic.eq_refl).
   have TR:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type r view other Member ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.type_targets;rewrite Shape;right;right;left;reflexivity).
   exact(proj1(ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view _ _ _ TL TR Equation Active)).
 - have Same:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite -Same.
Qed.
Lemma compare_false op r:
 List.In r NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op ->is_zero(Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Different Active.
 have[SelectedCompare _]:=NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.selected_factors view op Active. rewrite -(NutProof.CRegisterAddReferencePattern.CRegisterAddReferencePattern.compare_identity op)in SelectedCompare.
 have Selected:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)view(NutProof.CRegisterAddReferencePattern.CRegisterAddReferencePattern.row_member op)SelectedCompare.
 have Check:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate op)Member.
 move/negbTE:Different=>Different. rewrite /check Different orFb in Check.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)14936%num 32(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits r)MB MS(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite MV NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)32(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits r)LB LS Size MT(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits r)==Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Compare;last exact Compare.
 have Other:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern r view Member ltac:(by rewrite Compare).
 move/orP:Check=>[CrossDifferent|/andP[/eqP LowMask /eqP LowLiteral]].
 - have[W1 _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.padded(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op)(NutProof.CRegisterAddReferencePattern.CRegisterAddReferencePattern.row_member op).
   have[W2 _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.row op))(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.
 - have Low:=f_equal(low 7)Other.
   rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (Logic.eq_refl true:7<=32))LowMask LowLiteral in Low.
   have And:=andB1(low 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite size_low in And. rewrite And in Low.
   have Field:extract 6 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5.
   { rewrite -(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 7 _ Logic.eq_refl)Low. reflexivity. }
   have NZ:=NutProof.CRegisterAddReferencePattern.CRegisterAddReferencePattern.selected_rs_nonzero view op Active. rewrite Field eqxx in NZ. discriminate NZ.
Qed.
Theorem excludes_row op r:
 List.In r NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op ->is_zero(Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Different Active. have Off:=compare_false op r Member Different Active.
 case Shape:(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.and_other r)=>[other|].
 - have Pending:List.In(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements r).
   { unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement in Pending. rewrite Shape in Pending.
   have Equation:=NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member Pending.
   have TL:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type r view(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)Member(or_introl Logic.eq_refl).
   have TR:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type r view other Member ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.type_targets;rewrite Shape;right;right;left;reflexivity).
   exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)other TL TR(or_introl Off)Equation).
 - have Same:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.
Theorem family_excludes op:
 is_zero(Store.acc(NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->forall id,List.In id NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.targets ->id!=NutProof.CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.guard op ->Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active id Member Different. apply List.in_app_or in Member as[Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as[r[Same RM]]. subst id. exact(excludes_row op r RM Different Active).
 - subst id. exact(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.disabled_false view).
Qed.
End Actual.
End CRegisterAddReferenceExclusion.
