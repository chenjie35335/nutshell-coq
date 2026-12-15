From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DecoderMaskExtract CBasicImmediateReferenceSelection ActualBooleanAndFactors BooleanNodeZero DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module ReferenceCBasicImmediateGuardExclusion.









Definition excluded_rd op:=match op with NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CLUI=>from_nat 5 2|_=>zeros 5 end.
Definition check op r := (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op) ||
 (andB(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row op))(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)!=andB(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 r)(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row op))) ||
 ((extract 11 7(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)==ones 5)&&(extract 11 7(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 r)==excluded_rd op)).
Lemma certificate op:all(check op)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma cli_rd_nonzero:
 is_zero(Store.acc(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CLI)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=zeros 5.
Proof.
 move=>Active. have On:=NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.selected_partner view NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CLI Active.
 have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(187,59)40430%num _ Logic.eq_refl Logic.eq_refl.
 have[T _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(187,60)40428%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 have Field:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40430%num 14936%num 11 7(187,59)Logic.eq_refl Logic.eq_refl.
 apply/negP. move/eqP=>Zero. rewrite Field Zero in Value.
 change(Store.acc 40428%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Value.
 rewrite Value in On. discriminate On.
Qed.
Lemma selected_rd_exclusion op:
 is_zero(Store.acc(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=excluded_rd op.
Proof. destruct op;[exact(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.caddi_rd_nonzero view)|exact cli_rd_nonzero|exact(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.clui_rd_not_two view)]. Qed.
Lemma compare_false op r:
 List.In r NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op ->is_zero(Store.acc(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Different Active.
 have SelectedCompare:=NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.selected_compare view op Active.
 have Selected:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row op)view(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row_member op)SelectedCompare.
 have Check:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate op)Member.
 move/negbTE:Different=>Different. rewrite /check Different orFb in Check.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)14936%num 32(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits r)MB MS(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite MV NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)32(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits r)LB LS Size MT(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits r)==Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Compare;last exact Compare.
 have Other:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern r view Member ltac:(by rewrite Compare).
 move/orP:Check=>[CrossDifferent|/andP[/eqP FieldMask /eqP FieldLiteral]].
 -
 have[W1 _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.padded(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row op)(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row_member op).
   have[W2 _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row op))(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.

 - have Field:=f_equal(extract 11 7)Other.
   rewrite DecoderMaskExtract.DecoderMaskExtract.extract_andB FieldMask in Field.
   have Keep:=andB1(extract 11 7(low 32(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))). rewrite size_extract in Keep.
   rewrite Keep FieldLiteral(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl)in Field.
   have NZ:=selected_rd_exclusion op Active. rewrite Field eqxx in NZ. discriminate NZ.

Qed.
Theorem excludes_row op r:
 List.In r NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op ->is_zero(Store.acc(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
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
 is_zero(Store.acc(NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->forall id,List.In id NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.targets ->id!=NutProof.CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard op ->Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active id Member Different. apply List.in_app_or in Member as[Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as[r[Same RM]]. subst id. exact(excludes_row op r RM Different Active).
 - subst id. exact(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.disabled_false view).
Qed.
End Actual.
End ReferenceCBasicImmediateGuardExclusion.
