From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTLSUInnerTransitionView DUTLSUInnerStateFrame ParameterizedRFTransitionCone.
Module DUTLSUInnerStateTransition.







Definition lane:=NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
Theorem next_state {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size(Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 Store.acc 45243%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44960%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) then NutProof.DUTLSUInnerTransitionView.DUTLSUInnerTransitionView.value_45242(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [::false;false].
Proof.
 intros CurrentSize.
 have [Typ [Size Norm]]:=NutProof.DUTLSUInnerTransitionView.DUTLSUInnerTransitionView.field_45242 view CurrentSize.
 have Low:=low_size(Store.acc 45242%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Size in Low. rewrite Low in Norm.
 have [word [Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 45243%num 2 44961%num
 (NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_prefix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_suffix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_prefix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_suffix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_body lane)
 (NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_split lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_split lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg_member lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_before lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_after lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_after lane).
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value (NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_body lane) choices phase [::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 45243%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 unfold NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.drive_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr] in Value. rewrite Typ !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn in Value. rewrite ?subnn ?zext0 in Value.
 have Same:=Some_inj Value. rewrite -Same in Next. rewrite Next.
 destruct(is_zero(Store.acc 44960%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Size) Norm.
 - reflexivity.
Qed.
Print Assumptions next_state.
End DUTLSUInnerStateTransition.
