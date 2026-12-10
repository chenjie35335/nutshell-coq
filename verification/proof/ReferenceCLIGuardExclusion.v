From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require CBasicImmediateReferenceSelection ActualBooleanAndFactors BooleanNodeZero DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module ReferenceCLIGuardExclusion.
Module F:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.
Module O:=CBasicImmediateSelection.CBasicImmediateSelection.

Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module TFN:=LoFormalNodeEquations.LoFormalNodeEquations.
Definition check r := (B.class_id r==F.guard O.CLI) ||
 (andB(G.literal32(F.row O.CLI))(G.mask32 r)!=andB(G.literal32 r)(G.mask32(F.row O.CLI))).
Lemma certificate:all check B.all_rows=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma compare_false r:
 List.In r B.all_rows ->B.class_id r!=F.guard O.CLI ->is_zero(Store.acc(F.guard O.CLI)(L.lane_store view))=false ->Store.acc(B.guard_id r)(L.lane_store view)=[::false].
Proof.
 move=>Member Different Active.
 have SelectedCompare:=F.selected_compare view O.CLI Active.
 have Selected:=G.selected_pattern(F.row O.CLI)view(F.row_member O.CLI)SelectedCompare.
 have Check:=TFN.all_list_member _ _ _ _ certificate Member.
 move/negbTE:Different=>Different. rewrite /check Different orFb in Check.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)B.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::](V.view_types view)(L.lane_store view)(B.mask_id r)14936%num 32(B.mask_width r)(B.mask_bits r)MB MS(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(B.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(B.mask_id r)(L.lane_store view))=32 by rewrite MV P.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::](V.view_types view)(L.lane_store view)(B.guard_id r)(B.mask_id r)32(B.literal_width r)(B.literal_bits r)LB LS Size MT(B.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-B.literal_width r)(B.literal_bits r)==Store.acc(B.mask_id r)(L.lane_store view))in Compare;last exact Compare.
 have Other:=G.selected_pattern r view Member ltac:(by rewrite Compare).
 have CrossDifferent:=Check.
 have[W1 _]:=proj1(List.Forall_forall _ _)G.padded(F.row O.CLI)(F.row_member O.CLI).
   have[W2 _]:=proj1(List.Forall_forall _ _)G.padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(L.lane_store view)))(G.mask32(F.row O.CLI))(G.mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.

Qed.
Theorem excludes_row r:
 List.In r B.all_rows ->B.class_id r!=F.guard O.CLI ->is_zero(Store.acc(F.guard O.CLI)(L.lane_store view))=false ->Store.acc(B.class_id r)(L.lane_store view)=[::false].
Proof.
 move=>Member Different Active. have Off:=compare_false r Member Different Active.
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
Theorem family_excludes:
 is_zero(Store.acc(F.guard O.CLI)(L.lane_store view))=false ->forall id,List.In id G.targets ->id!=F.guard O.CLI ->Store.acc id(L.lane_store view)=[::false].
Proof.
 move=>Active id Member Different. apply List.in_app_or in Member as[Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as[r[Same RM]]. subst id. exact(excludes_row r RM Different Active).
 - subst id. exact(G.disabled_false view).
Qed.
End Actual.
End ReferenceCLIGuardExclusion.
