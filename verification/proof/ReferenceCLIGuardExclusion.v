From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require CBasicImmediateReferenceSelection ActualBooleanAndFactors BooleanNodeZero DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module ReferenceCLIGuardExclusion.









Definition check r := (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard CBasicImmediateSelection.CBasicImmediateSelection.CLI) ||
 (andB(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row CBasicImmediateSelection.CBasicImmediateSelection.CLI))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)!=andB(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 r)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row CBasicImmediateSelection.CBasicImmediateSelection.CLI))).
Lemma certificate:all check ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma compare_false r:
 List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard CBasicImmediateSelection.CBasicImmediateSelection.CLI ->is_zero(Store.acc(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard CBasicImmediateSelection.CBasicImmediateSelection.CLI)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Different Active.
 have SelectedCompare:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.selected_compare view CBasicImmediateSelection.CBasicImmediateSelection.CLI Active.
 have Selected:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row CBasicImmediateSelection.CBasicImmediateSelection.CLI)view(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row_member CBasicImmediateSelection.CBasicImmediateSelection.CLI)SelectedCompare.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificate Member.
 move/negbTE:Different=>Different. rewrite /check Different orFb in Check.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)14936%num 32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits r)MB MS(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits r)LB LS Size MT(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits r)==Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))in Compare;last exact Compare.
 have Other:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern r view Member ltac:(by rewrite Compare).
 have CrossDifferent:=Check.
 have[W1 _]:=proj1(List.Forall_forall _ _)ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.padded(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row CBasicImmediateSelection.CBasicImmediateSelection.CLI)(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row_member CBasicImmediateSelection.CBasicImmediateSelection.CLI).
   have[W2 _]:=proj1(List.Forall_forall _ _)ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.row CBasicImmediateSelection.CBasicImmediateSelection.CLI))(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.

Qed.
Theorem excludes_row r:
 List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard CBasicImmediateSelection.CBasicImmediateSelection.CLI ->is_zero(Store.acc(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard CBasicImmediateSelection.CBasicImmediateSelection.CLI)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Different Active. have Off:=compare_false r Member Different Active.
 case Shape:(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.and_other r)=>[other|].
 - have Pending:List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements r).
   { unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement in Pending. rewrite Shape in Pending.
   have Equation:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member Pending.
   have TL:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type r view(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)Member(or_introl Logic.eq_refl).
   have TR:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.actual_type r view other Member ltac:(unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.type_targets;rewrite Shape;right;right;left;reflexivity).
   exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)other TL TR(or_introl Off)Equation).
 - have Same:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.
Theorem family_excludes:
 is_zero(Store.acc(CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard CBasicImmediateSelection.CBasicImmediateSelection.CLI)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->forall id,List.In id ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.targets ->id!=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.guard CBasicImmediateSelection.CBasicImmediateSelection.CLI ->Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active id Member Different. apply List.in_app_or in Member as[Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as[r[Same RM]]. subst id. exact(excludes_row r RM Different Active).
 - subst id. exact(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.disabled_false view).
Qed.
End Actual.
End ReferenceCLIGuardExclusion.
