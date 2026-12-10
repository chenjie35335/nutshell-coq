From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryCacheTransitionView DUTMemoryCacheStateFrame ParameterizedRFTransitionCone.
Module DUTMemoryCacheTransition.
Definition lane:=DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.CacheState.
Theorem next_state {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 ->
 Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) then DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3435(ActualRegisterLane.ActualRegisterLane.lane_store view) else [::false;false;false].
Proof.
 intros CurrentSize.
 have [Typ [Size Norm]]:=DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.field_3435 view CurrentSize.
 have Low:=low_size(Store.acc 3435%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Size in Low. rewrite Low in Norm.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 3436%num 3 61%num
 (DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_prefix lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_suffix lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_prefix lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_suffix lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_body lane)
 (DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_split lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_split lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.reg_member lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_before lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_after lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_after lane).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_body lane) choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody 3436%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 unfold DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr] in Value. rewrite Typ !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn in Value. rewrite ?subnn ?zext0 in Value.
 have Same:=Some_inj Value. rewrite -Same in Next. rewrite Next.
 destruct(is_zero(Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Size) Norm.
 - reflexivity.
Qed.
Lemma next_width_three {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=3.
Proof.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 3436%num 3 61%num
 (DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_prefix lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_suffix lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_prefix lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_suffix lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_body lane)
 (DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_split lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_split lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.reg_member lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_before lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.decl_after lane)(DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.drive_after lane).
 by rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Print Assumptions next_state.
Print Assumptions next_width_three.
End DUTMemoryCacheTransition.
