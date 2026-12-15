From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerCounterDriver MDUDividerCounterWidth ParameterizedRFTransitionCone.
Module MDUDividerCounterHold.





Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem shift_driver:
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 ->
 Store.acc 44496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 1(LoCircuit.LoCircuit.fit(Fuint 6)(Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 move=>State.
 have[G1[G2[G3 Rest]]]:=MDUDividerStateGuards.MDUDividerStateGuards.actual_guards view 2 Logic.eq_refl State.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 2 Logic.eq_refl State.
 change(Store.acc 44527%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in G1.
 change(Store.acc 44532%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in G2.
 change(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in New.
 have Held:=NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.field_type view 44497%num(Fuint 6)ltac:(cbn[NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.fields List.In];tauto).
 have Skip:=NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.node_type view _ _ NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.node_check7 44530%num ltac:(cbn[List.In];tauto).
 have T1:=NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.node_type view _ _ NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.node_check6 44531%num ltac:(cbn[List.In];tauto).
 have[T2 V2]:=NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.mux_value view 44529%num 44532%num 44497%num 44531%num 6 6 true Held T1 G2 ltac:(cbn[NutProof.MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 have[T3 V3]:=NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.mux_value view 44524%num 44527%num 44530%num 44529%num 7 6 false Skip T2 G1 ltac:(cbn[NutProof.MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 have[T4 V4]:=NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.mux_value view 44496%num 44523%num 44497%num 44524%num 6 7 false Held T3 New ltac:(cbn[NutProof.MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 change(Store.acc 44529%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(zext 0(Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 change(Store.acc 44524%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 1(Store.acc 44529%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 change(Store.acc 44496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 0(Store.acc 44524%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 by rewrite V4 V3 V2 !zext0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem shift_next:
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 ->
 Store.acc 44497%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44393%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then low 6(Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else zeros 6.
Proof.
 move=>State.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 2 Logic.eq_refl State.
 rewrite(NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.next_from_raw view reset Reset)(shift_driver State)Reset NutProof.MDUDividerCounterDriver.MDUDividerCounterDriver.low6_widen.
 destruct reset;reflexivity.
Qed.
End Actual.
Theorem shift_transition choices k older i0 s0 i1 s1 tokens stores
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 if is_zero(Store.acc 44393%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 44497%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else zeros 6.
Proof.
 move=>History State.
 rewrite(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_current choices _ _ _ _ _ _ _ before after)
 -(MDUDividerCounterRegister.MDUDividerCounterRegister.actual_next before)(shift_next before State).
 have Width:=MDUDividerCounterWidth.MDUDividerCounterWidth.history_width choices k s0 tokens stores History older i0 before.
 by rewrite -{1}Width low_size.
Qed.
Print Assumptions shift_driver.
Print Assumptions shift_next.
Print Assumptions shift_transition.
End MDUDividerCounterHold.
