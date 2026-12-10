From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTLSUInnerTransitionView DUTLSUInnerStateFrame ParameterizedRFTransitionCone.
Module DUTLSUInnerStateTransition.
Module B:=DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.
Module D:=DUTLSUInnerTransitionView.DUTLSUInnerTransitionView.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition lane:=B.InnerState.
Theorem next_state {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 size(Store.acc 45243%num(L.lane_store view))= 2 ->
 Store.acc 45243%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 44960%num(L.lane_store view)) then D.value_45242(L.lane_store view) else [::false;false].
Proof.
 intros CurrentSize.
 have [Typ [Size Norm]]:=D.field_45242 view CurrentSize.
 have Low:=low_size(Store.acc 45242%num(L.lane_store view)). rewrite Size in Low. rewrite Low in Norm.
 have [word [Value Next]]:=L.lane_driver_value view 45243%num 2 44961%num
 (B.decl_prefix lane)(B.decl_suffix lane)(B.drive_prefix lane)(B.drive_suffix lane)(B.drive_body lane)
 (B.decl_split lane)(B.drive_split lane)(B.reg_member lane)(B.decl_before lane)(B.decl_after lane)(B.drive_after lane).
 rewrite (F.invalid_free_value (B.drive_body lane) choices phase [::](F.ConnectionBody 45243%num)(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.drive_body in Value. rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr] in Value. rewrite Typ !P.value_ref P.value_literal in Value.
 cbn in Value. rewrite ?subnn ?zext0 in Value.
 have Same:=Some_inj Value. rewrite -Same in Next. rewrite Next.
 destruct(is_zero(Store.acc 44960%num(L.lane_store view))).
 - by rewrite (P.fit_at_width _ _ Size) Norm.
 - reflexivity.
Qed.
Print Assumptions next_state.
End DUTLSUInnerStateTransition.
