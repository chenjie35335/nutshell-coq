From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerActualSkip MDUDividerCounterDriver MDUDividerAbsoluteValue.
Module MDUDividerSkipInitialization.








Ltac member:=apply MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.pending;cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto.
Local Opaque TE.vtyp NutCoreModel.lo_module_0_stmts.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem divisor_zero_bit:
 Store.acc 44552%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44552%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 44388%num)(@Econst VarOrder.T(Fuint 64)(zeros 64)))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.divisor_port_type view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 change(Store.acc 44552%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(zeros 64)))in Value.
 unfold LoFirrtl.binop_bcmp in Value.
 rewrite(MDUDividerAbsoluteValue.MDUDividerAbsoluteValue.divisor_port_width view)size_zeros maxnn subnn !zext0 in Value.
 have Width:size[::Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64]= 1 by reflexivity.
 by rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ Width)in Value.
Qed.
Theorem state1_raw:
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 44496%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)
 (if Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64 then zeros 7 else Store.acc 44551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State.
 have[G1[G2[G3 Rest]]]:=MDUDividerStateGuards.MDUDividerStateGuards.actual_guards view 1 Logic.eq_refl State.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 1 Logic.eq_refl State.
 change(Store.acc 44527%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in G1.
 change(Store.acc 44523%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in New.
 have Held:=MDUDividerCounterDriver.MDUDividerCounterDriver.field_type view 44497%num(Fuint 6)ltac:(cbn[MDUDividerCounterDriver.MDUDividerCounterDriver.fields List.In];tauto).
 have SkipType:=MDUDividerCounterDriver.MDUDividerCounterDriver.node_type view _ _ MDUDividerCounterDriver.MDUDividerCounterDriver.node_check7 44551%num ltac:(cbn[List.In];tauto).
 have RestType:=MDUDividerCounterDriver.MDUDividerCounterDriver.node_type view _ _ MDUDividerCounterDriver.MDUDividerCounterDriver.node_check6 44529%num ltac:(cbn[List.In];tauto).
 have[ST SV]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44530%num(@Emux VarOrder.T(@Eref VarOrder.T 44552%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 44551%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in ST. rewrite SkipType in ST.
 change(TE.vtyp 44530%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7)in ST.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in SV. cbn[LoFirrtl.type_of_fexpr]in SV.
 rewrite SkipType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal divisor_zero_bit is_zero_singleton negbK in SV.
 rewrite ?zext0 in SV.
 change(Store.acc 44530%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(if Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64 then zeros 7 else Store.acc 44551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in SV.
 have[T1 V1]:=MDUDividerCounterDriver.MDUDividerCounterDriver.mux_value view 44524%num 44527%num 44530%num 44529%num 7 6 true ST RestType G1 ltac:(cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 have[T2 V2]:=MDUDividerCounterDriver.MDUDividerCounterDriver.mux_value view 44496%num 44523%num 44497%num 44524%num 6 7 false Held T1 New ltac:(cbn[MDUDividerCounterDriverBindings.MDUDividerCounterDriverBindings.statements List.In];tauto).
 change(Store.acc 44524%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 0(Store.acc 44530%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 44496%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(zext 0(Store.acc 44524%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 by rewrite V2 V1 SV !zext0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem state1_next:
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 exists reset,Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] /\
 Store.acc 44497%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if reset then zeros 6 else
 if Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64 then zeros 6 else low 6(Store.acc 44551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 1 Logic.eq_refl State.
 exists reset. split;first exact Reset.
 rewrite(MDUDividerCounterDriver.MDUDividerCounterDriver.next_from_raw view reset Reset)(state1_raw State)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:6<=7)).
 destruct reset;first reflexivity.
 case:(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64);[exact(low_zeros 6 7)|reflexivity].
Qed.
End Actual.
Theorem state1_next_value choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 exists reset,Store.acc 44393%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] /\
 to_Zpos(Store.acc 44497%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=
 if reset then 0%Z else
 if Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64 then 0%Z
 else MDUDividerSkipMath.MDUDividerSkipMath.skip(MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.dividend_log(ActualRegisterLane.ActualRegisterLane.lane_store view))(MDUDividerLog2HistoryBounds.MDUDividerLog2HistoryBounds.divisor_log(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>History State. have[reset[Reset Next]]:=state1_next view State.
 exists reset. split;first exact Reset.
 rewrite Next. destruct reset;first exact(to_Zpos_zeros 6).
 case:(Store.acc 44388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==zeros 64);first exact(to_Zpos_zeros 6).
 exact(proj2(MDUDividerActualSkip.MDUDividerActualSkip.actual_value choices k states tokens stores previous inputs view History)).
Qed.
Print Assumptions state1_raw.
Print Assumptions state1_next.
Print Assumptions state1_next_value.
End MDUDividerSkipInitialization.
