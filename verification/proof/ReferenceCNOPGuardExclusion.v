From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceCSUBGuardExclusion DecoderMaskExtract ReferenceCLegalityNodes ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusionTypes DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module ReferenceCNOPGuardExclusion.
Import ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Lemma selected_member:List.In row_25087 all_rows.
Proof. unfold all_rows;do 40 right;left;reflexivity. Qed.
Lemma disjoint_table :
 all(fun r=>(class_id r==25087%num) || (class_id r==26383%num) ||
 (andB(literal32 row_25087)(mask32 r) != andB(literal32 r)(mask32 row_25087)))all_rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma compare_false r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In r all_rows -> class_id r != 25087%num -> class_id r != 26383%num ->
 is_zero(Store.acc(25087%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Member Different NoAddi Active.
 have Selected:=selected_pattern row_25087 view selected_member Active.
 have CrossDifferent:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint_table Member.
 move/negbTE:Different=>Different. move/negbTE:NoAddi=>NoAddi. rewrite Different NoAddi !orFb in CrossDifferent.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r Member.
 have [MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase [::] _ _ (mask_id r)(14936%num)32(mask_width r)(mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(node_equation view r _ _ Member (or_introl Logic.eq_refl)).
 have Size:size(Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] _ _ (guard_id r)(mask_id r)32(literal_width r)(literal_bits r)LB LS Size MT (node_equation view r _ _ Member (or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-literal_width r)(literal_bits r)==Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))in Compare.
 - have Other:=selected_pattern r view Member ltac:(by rewrite Compare).
   have [W1 _]:=proj1(List.Forall_forall _ _)padded row_25087 selected_member.
   have [W2 _]:=proj1(List.Forall_forall _ _)padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))(mask32 row_25087)(mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.
 - exact Compare.
Qed.
Lemma actual_type r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In r all_rows -> List.In id(type_targets r) -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 intros RM Member. apply(ReferenceBitwiseGuardExclusionTypes.ReferenceBitwiseGuardExclusionTypes.actual_type view).
 have Row:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ types_certificate RM.
 exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row Member)).
Qed.
Lemma nop_rd_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 25087%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5.
Proof.
 move=>Active. have Pattern:=selected_pattern row_25087 view selected_member Active.
 have Match:literal32 row_25087=low 32(andB(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(mask32 row_25087)).
 { rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
   change(literal32 row_25087=andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(mask32 row_25087)).
   exact(esym Pattern). }
 exact(DecoderMaskExtract.DecoderMaskExtract.fitted_masked_match_field 11 7 32 _ (mask32 row_25087)(literal32 row_25087)Logic.eq_refl Logic.eq_refl Match).
Qed.
Lemma addi_false {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 25087%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 26383%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active. have RD:=nop_rd_zero view Active.
 have Other:=ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40444 view.
 rewrite RD eqxx /= in Other.
 have Member:List.In row_26383 all_rows by unfold all_rows;repeat first[left;reflexivity|right].
 have Equation:=node_equation view row_26383 26383%num
 (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 40445%num)(@Eref VarOrder.T 40444%num))Member
 ltac:(apply List.in_or_app;right;left;reflexivity).
 have LeftType:=actual_type row_26383 view 40445%num Member(or_introl Logic.eq_refl).
 have RightType:=ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40444 view.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Equation Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite ?zext0 in Value.
 change(Store.acc 26383%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 40445%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 40444%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite Other UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB andbF in Value. exact Value.
Qed.
Theorem excludes_row r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In r all_rows -> class_id r != 25087%num ->
 is_zero(Store.acc(25087%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Member Different Active.
 case Addi:(class_id r==26383%num).
 { move/eqP:Addi=>Same. rewrite Same. exact(addi_false view Active). }
 have NoAddi:class_id r !=26383%num by rewrite Addi.
 have FalseCompare:=compare_false r view Member Different NoAddi Active.
 case Shape:(and_other r)=>[other|].
 - have Pending:List.In(class_statement r)(row_statements r).
   { unfold row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold class_statement in Pending. rewrite Shape in Pending.
   have Equation:=node_equation view r _ _ Member Pending.
   have LeftType:=actual_type r view (guard_id r) Member (or_introl Logic.eq_refl).
   have RightType:=actual_type r view other Member ltac:(unfold type_targets;rewrite Shape;right;right;left;reflexivity).
   have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Equation Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
   rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
   cbn[LoFirrtl.ebinop_op] in Value. rewrite ?zext0 in Value.
   change(Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc other(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
   rewrite FalseCompare UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Value. exact Value.
 - have Same:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.

Definition targets := map class_id all_rows++[::(26816%num)].
Lemma disabled_position : ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position(193,45)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma disabled_statement : ReferenceAddPathTypeMembers.reference_type_position_statement(193,45)=
 @Snode VarOrder.T(26816%num)(@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(39865%num))(@Econst VarOrder.T(Fuint 1)[::false])).
Proof. vm_compute. reflexivity. Qed.
Lemma disabled_false {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(26816%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have Member:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (193,45) disabled_position.
 rewrite disabled_statement in Member.
 have Equation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (ReferenceAddPathTypeMembers.type_source_snode_pending _ _ _ Member).
 have Typ:=ReferenceBitwiseGuardExclusionTypes.ReferenceBitwiseGuardExclusionTypes.actual_type view (39865%num) ltac:(unfold ReferenceBitwiseGuardExclusionTypes.ReferenceBitwiseGuardExclusionTypes.targets; do 145 right;left;reflexivity).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Equation Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite ?zext0 in Value.
 change(Store.acc(26816%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc(39865%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false]))in Value.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB andbF in Value. exact Value.
Qed.
Theorem family_excludes {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc(25087%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall id,List.In id targets -> id != 25087%num ->
 Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Active id Member Different. apply List.in_app_or in Member as [Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as [r [Same Member]]. subst id. exact(excludes_row r view Member Different Active).
 - subst id. exact(disabled_false view).
Qed.
End ReferenceCNOPGuardExclusion.
