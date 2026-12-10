From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTOperandRegisterView.
From NutProof Require Import DUTSub64Cone.
From NutProof Require DUTSubtractAdder ReferenceImmediateMuxSemantics DUTALUBitwise64WireTypes.
Module DUTSUBWAdder.
Theorem actual_adder {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 40 ->
 Store.acc 45791%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=dut_sub64_result65
 (Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))
 (Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Selected.
 have Equations:dut_add64_driver_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { unfold dut_add64_driver_equations,dut_add64_cone_stmts.
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,103)45868%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,104)45863%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,105)45867%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,106)45866%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,107)45865%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,108)45864%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,109)45862%num _ Logic.eq_refl Logic.eq_refl).
   apply List.Forall_cons;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(132,110)45791%num _ Logic.eq_refl Logic.eq_refl).
   constructor. }
 have FT:=DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.field_type view 41617%num(Fuint 7)ltac:(cbn[DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LT:=DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.field_type view 41619%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have RT:=DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.field_type view 41618%num(Fuint 64)ltac:(cbn[DUTALUBitwise64WireTypes.DUTALUBitwise64WireTypes.typed_fields List.In];tauto).
 have LW:size(Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41619_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RW:size(Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite(dut_operand_41618_from_register choices phase previous inputs states view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_[Adder _]]:=DUTSubtractAdder.DUTSubtractAdder.actual_subtract_adder_contract choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _(from_nat 7 40)Equations FT LT RT Selected Logic.eq_refl Logic.eq_refl Logic.eq_refl LW RW.
 exact Adder.
Qed.
End DUTSUBWAdder.
