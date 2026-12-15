From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusionTypes DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceFrontendCControlGuards ReferenceFrontendCLegalGuards CControlReferencePatterns ReferenceCLegalityNodes CRegisterAddReferenceExclusion BooleanNodeZero DecoderMaskExtract.
Module ReferenceCJALRGuardExclusion.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Definition ordinary (_:unit):=true.
Definition row (_:unit):=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790.
Definition guard (_:unit):VarOrder.T:=26790%num.
Lemma ordinary_member f : List.In(row f)all_rows.
Proof. exact(ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.members RVCFamilyGuards.RVCFamilyGuards.C_JALR ltac:(cbn[ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.families List.In];tauto)). Qed.
Lemma disjoint_table f : ordinary f=true ->
 all(fun r=>(class_id r==guard f) || ((class_id r==25679%num) ||
 (andB(literal32(row f))(mask32 r) != andB(literal32 r)(mask32(row f)))))all_rows=true.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Lemma compare_false f r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ordinary f=true -> List.In r all_rows -> class_id r != guard f ->class_id r!=25679%num ->
 is_zero(Store.acc(guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Member Different DifferentMV Active.
 have SelectedCompare:=CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view(row f)(ordinary_member f)Active.
 have Selected:=selected_pattern(row f)view(ordinary_member f)SelectedCompare.
 have CrossDifferent:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (disjoint_table f Ordinary)Member.
 move/negbTE:Different=>Different. move/negbTE:DifferentMV=>DifferentMV. rewrite Different DifferentMV !orFb in CrossDifferent.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r Member.
 have [MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase [::] _ _ (mask_id r)(14936%num)32(mask_width r)(mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(node_equation view r _ _ Member (or_introl Logic.eq_refl)).
 have Size:size(Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] _ _ (guard_id r)(mask_id r)32(literal_width r)(literal_bits r)LB LS Size MT (node_equation view r _ _ Member (or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-literal_width r)(literal_bits r)==Store.acc(mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))in Compare.
 - have Other:=selected_pattern r view Member ltac:(by rewrite Compare).
   have [W1 _]:=proj1(List.Forall_forall _ _)padded(row f)(ordinary_member f).
   have [W2 _]:=proj1(List.Forall_forall _ _)padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))(mask32(row f))(mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.
 - exact Compare.
Qed.
Lemma mv_false {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 26790%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 25679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active. have /andP[Match _]:=CControlReferencePatterns.CControlReferencePatterns.decoded_pattern view CControlCaptureDecode.CControlCaptureDecode.O.CJALR Active.
 have Field:=DecoderMaskExtract.DecoderMaskExtract.fitted_masked_match_field 6 2 64 (Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) (RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 29)) (RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 29)) (erefl true)(erefl _) (elimT eqP Match).
 change(extract 6 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5)in Field.
 have Partner:=ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40476 view. rewrite Field eqxx andbF in Partner.
 have Member:=ReferenceFrontendCLegalGuards.ReferenceFrontendCLegalGuards.members RVCFamilyGuards.RVCFamilyGuards.C_ADD ltac:(cbn[ReferenceFrontendCLegalGuards.ReferenceFrontendCLegalGuards.families List.In];tauto).
 have LeftType:=actual_type row_25679 view 40477%num Member(or_introl(erefl _)).
 have Equation:=node_equation view row_25679 _ _ Member ltac:(unfold row_statements;cbn[and_other];right;right;left;reflexivity).
 exact(BooleanNodeZero.BooleanNodeZero.and_zero _ _ _ _ _ 25679%num 40477%num 40476%num LeftType(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40476 view)(or_intror Partner)Equation).
Qed.
Theorem excludes_row f r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ordinary f=true -> List.In r all_rows -> class_id r != guard f ->
 is_zero(Store.acc(guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Member Different Active.
 case MV:(class_id r==25679%num).
 - have Same:=elimT eqP MV. rewrite Same. exact(mv_false view Active).
 - have DifferentMV:class_id r!=25679%num by rewrite MV.
 have FalseCompare:=compare_false f r view Ordinary Member Different DifferentMV Active.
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

Theorem family_excludes f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ordinary f=true -> is_zero(Store.acc(guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall id,List.In id targets -> id != guard f ->
 Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Active id Member Different. apply List.in_app_or in Member as [Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as [r [Same Member]]. subst id. exact(excludes_row f r view Ordinary Member Different Active).
 - subst id. exact(disabled_false view).
Qed.
End ReferenceCJALRGuardExclusion.
