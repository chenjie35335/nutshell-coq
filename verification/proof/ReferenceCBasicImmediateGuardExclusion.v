From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DecoderMaskExtract CBasicImmediateReferenceSelection ActualBooleanAndFactors BooleanNodeZero DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module ReferenceCBasicImmediateGuardExclusion.
Module F:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.
Module O:=CBasicImmediateSelection.CBasicImmediateSelection.

Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module TFN:=LoFormalNodeEquations.LoFormalNodeEquations.
Definition excluded_rd op:=match op with O.CLUI=>from_nat 5 2|_=>zeros 5 end.
Definition check op r := (B.class_id r==F.guard op) ||
 (andB(G.literal32(F.row op))(G.mask32 r)!=andB(G.literal32 r)(G.mask32(F.row op))) ||
 ((extract 11 7(G.mask32 r)==ones 5)&&(extract 11 7(G.literal32 r)==excluded_rd op)).
Lemma certificate op:all(check op)B.all_rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma cli_rd_nonzero:
 is_zero(Store.acc(F.guard O.CLI)(L.lane_store view))=false ->extract 11 7(Store.acc 14936%num(L.lane_store view))!=zeros 5.
Proof.
 move=>Active. have On:=F.selected_partner view O.CLI Active.
 have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(187,59)40430%num _ Logic.eq_refl Logic.eq_refl.
 have[T _]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(187,60)40428%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T P.value_ref P.value_literal in Value.
 have Field:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40430%num 14936%num 11 7(187,59)Logic.eq_refl Logic.eq_refl.
 apply/negP. move/eqP=>Zero. rewrite Field Zero in Value.
 change(Store.acc 40428%num(L.lane_store view)=[::false])in Value.
 rewrite Value in On. discriminate On.
Qed.
Lemma selected_rd_exclusion op:
 is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->extract 11 7(Store.acc 14936%num(L.lane_store view))!=excluded_rd op.
Proof. destruct op;[exact(F.caddi_rd_nonzero view)|exact cli_rd_nonzero|exact(F.clui_rd_not_two view)]. Qed.
Lemma compare_false op r:
 List.In r B.all_rows ->B.class_id r!=F.guard op ->is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->Store.acc(B.guard_id r)(L.lane_store view)=[::false].
Proof.
 move=>Member Different Active.
 have SelectedCompare:=F.selected_compare view op Active.
 have Selected:=G.selected_pattern(F.row op)view(F.row_member op)SelectedCompare.
 have Check:=TFN.all_list_member _ _ _ _ (certificate op)Member.
 move/negbTE:Different=>Different. rewrite /check Different orFb in Check.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)B.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::](V.view_types view)(L.lane_store view)(B.mask_id r)14936%num 32(B.mask_width r)(B.mask_bits r)MB MS(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(B.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(B.mask_id r)(L.lane_store view))=32 by rewrite MV P.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::](V.view_types view)(L.lane_store view)(B.guard_id r)(B.mask_id r)32(B.literal_width r)(B.literal_bits r)LB LS Size MT(B.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-B.literal_width r)(B.literal_bits r)==Store.acc(B.mask_id r)(L.lane_store view))in Compare;last exact Compare.
 have Other:=G.selected_pattern r view Member ltac:(by rewrite Compare).
 move/orP:Check=>[CrossDifferent|/andP[/eqP FieldMask /eqP FieldLiteral]].
 -
 have[W1 _]:=proj1(List.Forall_forall _ _)G.padded(F.row op)(F.row_member op).
   have[W2 _]:=proj1(List.Forall_forall _ _)G.padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(L.lane_store view)))(G.mask32(F.row op))(G.mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.

 - have Field:=f_equal(extract 11 7)Other.
   rewrite DecoderMaskExtract.DecoderMaskExtract.extract_andB FieldMask in Field.
   have Keep:=andB1(extract 11 7(low 32(Store.acc 14936%num(L.lane_store view)))). rewrite size_extract in Keep.
   rewrite Keep FieldLiteral(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl)in Field.
   have NZ:=selected_rd_exclusion op Active. rewrite Field eqxx in NZ. discriminate NZ.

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
End ReferenceCBasicImmediateGuardExclusion.
