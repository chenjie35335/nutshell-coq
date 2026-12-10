From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceBitwiseGuardExclusionBindings CSRReferenceSourceGuards CSRRegisterSourceKindDecode DecoderMaskDisjoint DecoderMaskSemantics UIntForwardingFacts.
Module ReferenceCSRGuardExclusion.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Definition main_guard (op:nat):VarOrder.T := match op with
 |1=>19917%num|2=>18992%num|3=>18066%num|5=>17133%num|6=>16207%num|7=>15276%num|_=>0%num end.
Definition selected op := match op with
 |1=>row_19917|2=>row_18992|3=>row_18066|5=>row_17133|6=>row_16207|7=>row_15276|_=>row_19917 end.
Definition mask32 := ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32.
Definition literal32 := ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32.
Lemma guard_identity op : List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations -> guard_id(selected op)=main_guard op.
Proof.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In].
 move=>[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op;reflexivity.
Qed.
Lemma selected_member op : List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations -> List.In(selected op)all_rows.
Proof.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In].
 move=>[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op;unfold selected,all_rows.
 - do 15 right;left;reflexivity.
 - do 14 right;left;reflexivity.
 - do 13 right;left;reflexivity.
 - do 12 right;left;reflexivity.
 - do 11 right;left;reflexivity.
 - do 10 right;left;reflexivity.
Qed.
Lemma disjoint_table op : List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 all(fun r=>(class_id r==main_guard op) ||
 (andB(literal32(selected op))(mask32 r) != andB(literal32 r)(mask32(selected op))))all_rows=true.
Proof.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In].
 move=>[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op;vm_compute;reflexivity.
Qed.
Theorem main_guard_true op {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc(main_guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In].
 move=>[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op;intro Pattern.
 - exact(CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_1 view Pattern).
 - exact(CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_2 view Pattern).
 - exact(CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_3 view Pattern).
 - exact(CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_5 view Pattern).
 - exact(CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_6 view Pattern).
 - exact(CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_7 view Pattern).
Qed.
Lemma compare_false op r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations -> List.In r all_rows -> class_id r != main_guard op ->
 is_zero(Store.acc(main_guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Member Different Active.
 have Selected:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern (selected op) view (selected_member op Ordinary) ltac:(by rewrite (guard_identity op Ordinary)).
 have CrossDifferent:=TFN.all_list_member _ _ _ _ (disjoint_table op Ordinary)Member.
 move/negbTE:Different=>Different. rewrite Different orFb in CrossDifferent.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r Member.
 have [MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase [::] _ _ (mask_id r)(14936%num)32(mask_width r)(mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(node_equation view r _ _ Member (or_introl Logic.eq_refl)).
 have Size:size(Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] _ _ (guard_id r)(mask_id r)32(literal_width r)(literal_bits r)LB LS Size MT (node_equation view r _ _ Member (or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-literal_width r)(literal_bits r)==Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))in Compare.
 - have Other:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern r view Member ltac:(by rewrite Compare).
   have [W1 _]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded(selected op)(selected_member op Ordinary).
   have [W2 _]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))(mask32(selected op))(mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.
 - exact Compare.
Qed.
Theorem excludes_row op r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations -> List.In r all_rows -> class_id r != main_guard op ->
 is_zero(Store.acc(main_guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Member Different Active.
 have FalseCompare:=compare_false op r view Ordinary Member Different Active.
 case Shape:(and_other r)=>[other|].
 - have Pending:List.In(class_statement r)(row_statements r).
   { unfold row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold class_statement in Pending. rewrite Shape in Pending.
   have Equation:=node_equation view r _ _ Member Pending.
   have LeftType:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.actual_type r view (guard_id r) Member (or_introl Logic.eq_refl).
   have RightType:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.actual_type r view other Member ltac:(unfold type_targets;rewrite Shape;right;right;left;reflexivity).
   have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Equation Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
   rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
   cbn[LoFirrtl.ebinop_op] in Value. rewrite ?zext0 in Value.
   change(Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc other(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
   rewrite FalseCompare UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Value. exact Value.
 - have Same:=TFN.all_list_member _ _ _ _ simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.

Theorem family_excludes op {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 forall id,List.In id ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets -> id != main_guard op ->
 Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Class Pattern id Member Different.
 have Active:is_zero(Store.acc(main_guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(main_guard_true op view Class Pattern).
 apply List.in_app_or in Member as[Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as[r[Same Member]]. subst id. exact(excludes_row op r view Class Member Different Active).
 - subst id. exact(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.disabled_false view).
Qed.
Print Assumptions main_guard_true.
Print Assumptions excludes_row.
Print Assumptions family_excludes.
End ReferenceCSRGuardExclusion.
