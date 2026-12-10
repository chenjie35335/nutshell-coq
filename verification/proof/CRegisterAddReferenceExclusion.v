From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require CRegisterAddReferencePattern ActualBooleanAndFactors BooleanNodeZero DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module CRegisterAddReferenceExclusion.
Module O:=CRegisterAddSourceTags.CRegisterAddSourceTags.
Module F:=CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.
Module Ptn:=CRegisterAddReferencePattern.CRegisterAddReferencePattern.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module TFN:=LoFormalNodeEquations.LoFormalNodeEquations.
Definition check op r := (B.class_id r==F.guard op) ||
 ((andB(G.literal32(F.row op))(G.mask32 r)!=andB(G.literal32 r)(G.mask32(F.row op))) ||
 ((low 7(G.mask32 r)==ones 7)&&(low 7(G.literal32 r)==from_nat 7 2))).
Lemma certificate op:all(check op)B.all_rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma compare_active r:List.In r B.all_rows ->is_zero(Store.acc(B.class_id r)(L.lane_store view))=false ->is_zero(Store.acc(B.guard_id r)(L.lane_store view))=false.
Proof.
 move=>Member Active. case Shape:(B.and_other r)=>[other|].
 - have Pending:List.In(B.class_statement r)(B.row_statements r).
   { unfold B.row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold B.class_statement in Pending. rewrite Shape in Pending.
   have Equation:=B.node_equation view r _ _ Member Pending.
   have TL:=G.actual_type r view(B.guard_id r)Member(or_introl Logic.eq_refl).
   have TR:=G.actual_type r view other Member ltac:(unfold B.type_targets;rewrite Shape;right;right;left;reflexivity).
   exact(proj1(ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view _ _ _ TL TR Equation Active)).
 - have Same:=TFN.all_list_member _ _ _ _ B.simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite -Same.
Qed.
Lemma compare_false op r:
 List.In r B.all_rows ->B.class_id r!=F.guard op ->is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->Store.acc(B.guard_id r)(L.lane_store view)=[::false].
Proof.
 move=>Member Different Active.
 have[SelectedCompare _]:=F.selected_factors view op Active. rewrite -(Ptn.compare_identity op)in SelectedCompare.
 have Selected:=G.selected_pattern(F.row op)view(Ptn.row_member op)SelectedCompare.
 have Check:=TFN.all_list_member _ _ _ _ (certificate op)Member.
 move/negbTE:Different=>Different. rewrite /check Different orFb in Check.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)B.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::](V.view_types view)(L.lane_store view)(B.mask_id r)14936%num 32(B.mask_width r)(B.mask_bits r)MB MS(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(B.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(B.mask_id r)(L.lane_store view))=32 by rewrite MV P.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::](V.view_types view)(L.lane_store view)(B.guard_id r)(B.mask_id r)32(B.literal_width r)(B.literal_bits r)LB LS Size MT(B.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-B.literal_width r)(B.literal_bits r)==Store.acc(B.mask_id r)(L.lane_store view))in Compare;last exact Compare.
 have Other:=G.selected_pattern r view Member ltac:(by rewrite Compare).
 move/orP:Check=>[CrossDifferent|/andP[/eqP LowMask /eqP LowLiteral]].
 - have[W1 _]:=proj1(List.Forall_forall _ _)G.padded(F.row op)(Ptn.row_member op).
   have[W2 _]:=proj1(List.Forall_forall _ _)G.padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(L.lane_store view)))(G.mask32(F.row op))(G.mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.
 - have Low:=f_equal(low 7)Other.
   rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (Logic.eq_refl true:7<=32))LowMask LowLiteral in Low.
   have And:=andB1(low 7(Store.acc 14936%num(L.lane_store view))). rewrite size_low in And. rewrite And in Low.
   have Field:extract 6 2(Store.acc 14936%num(L.lane_store view))=zeros 5.
   { rewrite -(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 7 _ Logic.eq_refl)Low. reflexivity. }
   have NZ:=Ptn.selected_rs_nonzero view op Active. rewrite Field eqxx in NZ. discriminate NZ.
Qed.
Theorem excludes_row op r:
 List.In r B.all_rows ->B.class_id r!=F.guard op ->is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->Store.acc(B.class_id r)(L.lane_store view)=[::false].
Proof.
 move=>Member Different Active. have Off:=compare_false op r Member Different Active.
 case Shape:(B.and_other r)=>[other|].
 - have Pending:List.In(B.class_statement r)(B.row_statements r).
   { unfold B.row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold B.class_statement in Pending. rewrite Shape in Pending.
   have Equation:=B.node_equation view r _ _ Member Pending.
   have TL:=G.actual_type r view(B.guard_id r)Member(or_introl Logic.eq_refl).
   have TR:=G.actual_type r view other Member ltac:(unfold B.type_targets;rewrite Shape;right;right;left;reflexivity).
   exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](V.view_types view)(L.lane_store view)(B.class_id r)(B.guard_id r)other TL TR(or_introl Off)Equation).
 - have Same:=TFN.all_list_member _ _ _ _ B.simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.
Theorem family_excludes op:
 is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->forall id,List.In id G.targets ->id!=F.guard op ->Store.acc id(L.lane_store view)=[::false].
Proof.
 move=>Active id Member Different. apply List.in_app_or in Member as[Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as[r[Same RM]]. subst id. exact(excludes_row op r RM Different Active).
 - subst id. exact(G.disabled_false view).
Qed.
End Actual.
End CRegisterAddReferenceExclusion.
