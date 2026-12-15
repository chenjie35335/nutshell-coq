From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceMInstructionFields ReferenceMULGuardExclusion ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusionTypes DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module ReferenceMInstructionGuardExclusion.



Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Definition targets:=NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.targets.
Lemma disjoint_table op :
 all(fun r=>(class_id r==(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)) ||
 (andB(NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.literal32 (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.row op))(NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.mask32 r) != andB(NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.literal32 r)(NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.mask32 (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.row op))))all_rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma compare_false op r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In r all_rows -> class_id r != (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op) ->
 is_zero(Store.acc((NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Member Different Active.
 have Selected:=NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.selected_pattern (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.row op) view (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.member op) Active.
 have CrossDifferent:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (disjoint_table op) Member.
 move/negbTE:Different=>Different. rewrite Different orFb in CrossDifferent.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r Member.
 have [MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase [::] _ _ (mask_id r)(14936%num)32(mask_width r)(mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(node_equation view r _ _ Member (or_introl Logic.eq_refl)).
 have Size:size(Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] _ _ (guard_id r)(mask_id r)32(literal_width r)(literal_bits r)LB LS Size MT (node_equation view r _ _ Member (or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-literal_width r)(literal_bits r)==Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))in Compare.
 - have Other:=NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.selected_pattern r view Member ltac:(by rewrite Compare).
   have [W1 _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.padded (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.row op) (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.member op).
   have [W2 _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.mask32 (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.row op))(NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.
 - exact Compare.
Qed.
Theorem excludes_row op r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In r all_rows -> class_id r != (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op) ->
 is_zero(Store.acc((NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Member Different Active.
 have FalseCompare:=compare_false op r view Member Different Active.
 case Shape:(and_other r)=>[other|].
 - have Pending:List.In(class_statement r)(row_statements r).
   { unfold row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold class_statement in Pending. rewrite Shape in Pending.
   have Equation:=node_equation view r _ _ Member Pending.
   have LeftType:=NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.actual_type r view (guard_id r) Member (or_introl Logic.eq_refl).
   have RightType:=NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.actual_type r view other Member ltac:(unfold type_targets;rewrite Shape;right;right;left;reflexivity).
   have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Equation Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
   rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
   cbn[LoFirrtl.ebinop_op] in Value. rewrite ?zext0 in Value.
   change(Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc other(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
   rewrite FalseCompare UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Value. exact Value.
 - have Same:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.

Theorem family_excludes op {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc((NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall id,List.In id targets -> id != (NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op) ->
 Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Active id Member Different. apply List.in_app_or in Member as [Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as [r [Same Member]]. subst id. exact(excludes_row op r view Member Different Active).
 - subst id. exact(NutProof.ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.disabled_false view).
Qed.
Print Assumptions excludes_row.
Print Assumptions family_excludes.
End ReferenceMInstructionGuardExclusion.
