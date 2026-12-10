From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusionTypes DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module ReferenceBitwiseGuardExclusion.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Definition mask32 r:=zext(32-mask_width r)(mask_bits r).
Definition literal32 r:=zext(32-literal_width r)(literal_bits r).
Lemma padded : List.Forall(fun r=>size(mask32 r)=32 /\ size(literal32 r)=32 /\ low 32(mask32 r)=mask32 r /\ low 32(literal32 r)=literal32 r)all_rows.
Proof. unfold all_rows;repeat(apply List.Forall_cons;[vm_compute;repeat constructor|]);constructor. Qed.
Lemma disjoint_table f : ordinary f=true ->
 all(fun r=>(class_id r==ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f) ||
 (andB(literal32(row f))(mask32 r) != andB(literal32 r)(mask32(row f))))all_rows=true.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Lemma selected_pattern r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In r all_rows -> is_zero(Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 andB(low 32(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))(mask32 r)=literal32 r.
Proof.
 intros Member Active. have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r Member.
 have [_ [_ [Mask Literal]]]:=proj1(List.Forall_forall _ _) padded r Member.
 have Low:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase [::] _ _ (mask_id r)(guard_id r)(14936%num)32 32(mask_width r)(mask_bits r)(literal_width r)(literal_bits r) Logic.eq_refl MB MS LB LS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (node_equation view r _ _ Member (or_introl Logic.eq_refl))
 (node_equation view r _ _ Member (or_intror(or_introl Logic.eq_refl))) Active.
 change(andB(low 32(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32(mask32 r))=low 32(literal32 r))in Low.
 by rewrite Mask Literal in Low.
Qed.
Lemma compare_false f r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ordinary f=true -> List.In r all_rows -> class_id r != ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Member Different Active.
 have Selected:=selected_pattern (row f) view (ordinary_member f) ltac:(by rewrite guard_identity).
 have CrossDifferent:=TFN.all_list_member _ _ _ _ (disjoint_table f Ordinary)Member.
 move/negbTE:Different=>Different. rewrite Different orFb in CrossDifferent.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r Member.
 have [MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase [::] _ _ (mask_id r)(14936%num)32(mask_width r)(mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(node_equation view r _ _ Member (or_introl Logic.eq_refl)).
 have Size:size(Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] _ _ (guard_id r)(mask_id r)32(literal_width r)(literal_bits r)LB LS Size MT (node_equation view r _ _ Member (or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-literal_width r)(literal_bits r)==Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))in Compare.
 - have Other:=selected_pattern r view Member ltac:(by rewrite Compare).
   have [W1 _]:=proj1(List.Forall_forall _ _)padded(row f)(ordinary_member f).
   have [W2 _]:=proj1(List.Forall_forall _ _)padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))(mask32(row f))(mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.
 - exact Compare.
Qed.
Lemma actual_type r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In r all_rows -> List.In id(type_targets r) -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 intros RM Member. apply(ReferenceBitwiseGuardExclusionTypes.ReferenceBitwiseGuardExclusionTypes.actual_type view).
 have Row:=TFN.all_list_member _ _ _ _ types_certificate RM.
 exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ Row Member)).
Qed.
Theorem excludes_row f r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ordinary f=true -> List.In r all_rows -> class_id r != ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Member Different Active.
 have FalseCompare:=compare_false f r view Ordinary Member Different Active.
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
 - have Same:=TFN.all_list_member _ _ _ _ simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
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
Theorem family_excludes f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ordinary f=true -> is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall id,List.In id targets -> id != ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f ->
 Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Active id Member Different. apply List.in_app_or in Member as [Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as [r [Same Member]]. subst id. exact(excludes_row f r view Ordinary Member Different Active).
 - subst id. exact(disabled_false view).
Qed.
Print Assumptions excludes_row.
Print Assumptions family_excludes.
End ReferenceBitwiseGuardExclusion.
