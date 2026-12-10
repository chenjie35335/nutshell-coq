From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceBitwiseEffectSelection ReferenceRVCBitwiseSources CheckerRVCBitwiseReadAgreement DUTRVCBitwiseFunctionBindings ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusionTypes DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
From NutProof Require ReferenceCAndiGuardExclusion ReferenceCAndiSources ReferenceCAndiImmediate ReferenceRFActiveEffect.
Module ReferenceCAndiEffect.
Import ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.
Definition destination (_:unit):VarOrder.T:=25902%num.
Definition selected_index (_:unit):=30.
Definition selected_data (_:unit):VarOrder.T:=25901%num.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Definition expression store:=LoCircuit.LoCircuit.fit(Fuint 64)(andB(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 25905%num store))(Store.acc 23896%num store)).
Theorem actual_data {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 25901%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=expression(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have TLeft:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 25905%num (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25905%num ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.wide_targets (erefl true)).
 have TRight:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 23896%num(erefl true).
 have [T25904 E25904]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 25904%num _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (314,61)25904%num _ (erefl _)(erefl true))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T25904,E25904. rewrite TLeft in T25904,E25904. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E25904.
 have [T25903 E25903]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 25903%num _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (314,62)25903%num _ (erefl _)(erefl true))(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T25903,E25903. rewrite T25904 TRight maxnn in T25903,E25903.
 rewrite LoExpressionFacts.value_binary in E25903. cbn[LoFirrtl.type_of_fexpr]in E25903. rewrite ?T25904 ?TRight !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E25903.
 cbn[LoFirrtl.ebinop_op]in E25903. rewrite ?Nat.max_id ?subnn ?zext0 in E25903.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view (314,63)25901%num 25903%num 64(erefl _)(erefl true)T25903) E25903 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent E25904. reflexivity.
Qed.
Definition selected_row f:=WriteRow[::ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.guard f](Some(destination f))0(selected_data f).
Definition before f:=take(selected_index f)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Definition after f:=drop(selected_index f).+1 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Lemma rows_split f : ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.ordinary f=true ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=before f++selected_row f::after f.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Definition excluded_row f r:= (0<size(row_flags r)) &&
 (head(0%num)(row_flags r) \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets) &&
 (head(0%num)(row_flags r) != ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.guard f).
Lemma excluded_rows f : ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.ordinary f=true ->
 all(excluded_row f)(before f++after f)=true.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Lemma row_inactive f config r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.ordinary f=true ->
 is_zero(Store.acc(ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 excluded_row f r=true -> row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false.
Proof.
 intros Ordinary Active. unfold excluded_row. move/andP=>[/andP[Nonempty Member]Different].
 have Off:=family_excludes f view Ordinary Active _ (ReferenceBitwiseEffectSelection.ReferenceBitwiseEffectSelection.bool_member _ _ _ Member)Different.
 unfold row_active. destruct(row_flags r)as[|g rest]eqn:Flags;first discriminate Nonempty.
 cbn[head]in Off. cbn[all]. rewrite Off. reflexivity.
Qed.
Theorem actual_row_effect f config old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.ordinary f=true ->
 is_zero(Store.acc(ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=
 if lane_index config == to_nat(Store.acc(destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view))
 then low 64(Store.acc(selected_data f)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old.
Proof.
 intros Ordinary Active.
 have Off:List.Forall(fun r=>row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false)(before f++after f).
 { apply List.Forall_forall. intros r Member. exact(row_inactive f config r view Ordinary Active(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (excluded_rows f Ordinary)Member)). }
 apply List.Forall_app in Off as[Before After].
 rewrite(rows_split f Ordinary)(ReferenceBitwiseEffectSelection.ReferenceBitwiseEffectSelection.apply_inactive _ _ _ _ _ Before).
 change ((if (~~is_zero(Store.acc(ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))) && true && (lane_index config==to_nat(Store.acc(destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view))) then low 64(Store.acc(selected_data f)(ActualRegisterLane.ActualRegisterLane.lane_store view)) else apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after f)) = if lane_index config==to_nat(Store.acc(destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then low 64(Store.acc(selected_data f)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old).
 rewrite Active. cbn[negb andb].
 case Match:(lane_index config==to_nat(Store.acc(destination f)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Keep:=ReferenceBitwiseEffectSelection.ReferenceBitwiseEffectSelection.apply_inactive config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after f)[::]After.
 rewrite cats0 in Keep. exact Keep.
Qed.
Definition value (f:unit) store:=low 64(expression store).
Definition update f index store old:=
 if is_zero(Store.acc(8902%num)store) then
 if index==to_nat(Store.acc(destination f)store)then value f store else low 64 old
 else from_nat 64 0.
Lemma owned_effect f index owner old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.ordinary f=true ->
 is_zero(Store.acc(ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 ReferenceRFActiveEffect.ReferenceRFActiveEffect.owned_transition index(ActualRegisterLane.ActualRegisterLane.lane_store view)(Some owner)old=
 update f index(ActualRegisterLane.ActualRegisterLane.lane_store view)old.
Proof.
 intros Ordinary Active.
 unfold ReferenceRFActiveEffect.ReferenceRFActiveEffect.owned_transition,update.
 case Reset:(is_zero(Store.acc(8902%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 unfold ReferenceRFActiveEffect.ReferenceRFActiveEffect.effect.
 rewrite(actual_row_effect f _ old view Ordinary Active)(actual_data view).
 reflexivity.
Qed.
Theorem same_owner_reference_effect choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.ordinary f=true ->
 is_zero(Store.acc(ReferenceCAndiGuardExclusion.ReferenceCAndiGuardExclusion.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store,
 stores owner=Some issue_store /\ Nat.lt owner k /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word(Store.acc(8378%num)issue_store) /\
 forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 update f(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Slot Ordinary Active.
 have [Lanes Owner]:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.checker_owned_effect choices k states tokens stores History previous inputs view.
 have [issue_store [At [Before Instruction]]]:=Owner owner Slot.
 exists issue_store. split;first exact At. split;first exact Before. split;first exact Instruction.
 intros d Member. rewrite(Lanes d Member)Slot. exact(owned_effect f _ owner _ view Ordinary Active).
Qed.
Print Assumptions actual_data.
Print Assumptions same_owner_reference_effect.
End ReferenceCAndiEffect.
