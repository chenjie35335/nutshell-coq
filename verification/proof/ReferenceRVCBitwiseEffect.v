From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceBitwiseEffectSelection ReferenceRVCBitwiseSources CheckerRVCBitwiseReadAgreement DUTRVCBitwiseFunctionBindings ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusionTypes DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
Module ReferenceRVCBitwiseEffect.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Lemma disjoint_table f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 all(fun r=>(class_id r==ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f) ||
 (andB(literal32(row f))(mask32 r) != andB(literal32 r)(mask32(row f))))all_rows=true.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Lemma compare_false f r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true -> List.In r all_rows -> class_id r != ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Member Different Active.
 have Selected:=selected_pattern (row f) view (ordinary_member f) ltac:(by rewrite guard_identity).
 have CrossDifferent:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (disjoint_table f Ordinary)Member.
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
Theorem excludes_row f r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true -> List.In r all_rows -> class_id r != ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f ->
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
 - have Same:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.

Theorem family_excludes f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true -> is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall id,List.In id targets -> id != ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f ->
 Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Ordinary Active id Member Different. apply List.in_app_or in Member as [Member|[Same|Absent]];last contradiction.
 - apply List.in_map_iff in Member as [r [Same Member]]. subst id. exact(excludes_row f r view Ordinary Member Different Active).
 - subst id. exact(disabled_false view).
Qed.
Definition destination f : VarOrder.T := match f with
 ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F6=>25316%num|ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F7=>25461%num|_=>25604%num end.
Theorem actual_destination {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
Proof.
 intros Supported Active. have[Left _]:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.actual_fields view f Supported Active.
 rewrite(CheckerRVCBitwiseReadAgreement.CheckerRVCBitwiseReadAgreement.prime_index _ 9 7 (erefl _)).
 destruct f;try discriminate Supported.
 - exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view (318,50)25316%num 23659%num _ (erefl _)(erefl true)(erefl true)(size_extract 9 7 _)Left).
 - exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view (317,37)25461%num 23659%num _ (erefl _)(erefl true)(erefl true)(size_extract 9 7 _)Left).
 - exact(ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.port_cat view (316,24)25604%num 23659%num _ (erefl _)(erefl true)(erefl true)(size_extract 9 7 _)Left).
Qed.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Import ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.
Definition selected_index f := match f with F6=>25|F7=>26|F8=>27|_=>0 end.
Definition selected_data f := ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.out f.
Definition selected_row f:=WriteRow[::ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f](Some(destination f))0(selected_data f).
Definition before f:=take(selected_index f)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Definition after f:=drop(selected_index f).+1 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Lemma rows_split f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=before f++selected_row f::after f.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Definition excluded_row f r:= (0<size(row_flags r)) &&
 (head(0%num)(row_flags r) \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets) &&
 (head(0%num)(row_flags r) != ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f).
Lemma excluded_rows f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 all(excluded_row f)(before f++after f)=true.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Lemma row_inactive f config r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 excluded_row f r=true -> row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false.
Proof.
 intros Ordinary Active. unfold excluded_row. move/andP=>[/andP[Nonempty Member]Different].
 have Off:=family_excludes f view Ordinary Active _ (ReferenceBitwiseEffectSelection.ReferenceBitwiseEffectSelection.bool_member _ _ _ Member)Different.
 unfold row_active. destruct(row_flags r)as[|g rest]eqn:Flags;first discriminate Nonempty.
 cbn[head]in Off. cbn[all]. rewrite Off. reflexivity.
Qed.
Theorem actual_row_effect f config old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=
 if lane_index config == to_nat(Store.acc(destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view))
 then low 64(Store.acc(selected_data f)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old.
Proof.
 intros Ordinary Active.
 have Off:List.Forall(fun r=>row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false)(before f++after f).
 { apply List.Forall_forall. intros r Member. exact(row_inactive f config r view Ordinary Active(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (excluded_rows f Ordinary)Member)). }
 apply List.Forall_app in Off as[Before After].
 rewrite(rows_split f Ordinary)(ReferenceBitwiseEffectSelection.ReferenceBitwiseEffectSelection.apply_inactive _ _ _ _ _ Before).
 change ((if (~~is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))) && true && (lane_index config==to_nat(Store.acc(destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view))) then low 64(Store.acc(selected_data f)(ActualRegisterLane.ActualRegisterLane.lane_store view)) else apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after f)) = if lane_index config==to_nat(Store.acc(destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then low 64(Store.acc(selected_data f)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old).
 rewrite Active. cbn[negb andb].
 case Match:(lane_index config==to_nat(Store.acc(destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Keep:=ReferenceBitwiseEffectSelection.ReferenceBitwiseEffectSelection.apply_inactive config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after f)[::]After.
 rewrite cats0 in Keep. exact Keep.
Qed.
Print Assumptions actual_destination.
Print Assumptions actual_row_effect.
End ReferenceRVCBitwiseEffect.
