From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMemoryZeroWriteInstruction ReferenceMemoryZeroStoreBindings ReferenceMemoryZeroWriteBindings ImmediatePayloadNodeSemantics ReferenceSBDataSelectionBindings MscratchWriteOwnerZero ScalarNodeProjection ParameterizedRFTransitionCone.
Module ReferenceMemoryZeroStoreValues.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma mux_zero sink guard lhs rhs:
 (if is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))then is_zero(Store.acc rhs(ActualRegisterLane.ActualRegisterLane.lane_store view))else is_zero(Store.acc lhs(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Selected Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 cbn [LoFirrtl.type_of_fexpr].
 destruct(TE.vtyp lhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));destruct(TE.vtyp rhs(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;
 case Guard:(is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected|-*;
 first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Selected)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Selected)].
Qed.
Lemma ref_zero sink source:
 is_zero(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source) ->
 is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Zero Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero).
Qed.
Lemma connection_zero sink source:
 is_zero(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source) ->
 is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Zero[word[Value Sink]]. change(Some(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 injection Value as Same. rewrite Sink -Same. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero).
Qed.
Lemma extract_zero sink source hi:
 is_zero(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eprim_unop VarOrder.T(Uextr hi 0)(@Eref VarOrder.T source)) ->
 is_zero(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Zero Node. have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink source hi 0 Node.
 rewrite Value. have Word:=is_zero_zeros Zero. rewrite Word. by rewrite /extract low_zeros high_zeros zeros_is_zero.
Qed.
Theorem actual_normal_zero:
 (forall r,List.In r(drop 4 ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.store_rows) ->is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Compressed Getter.

 have Constant:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14680%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(apply ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.member_pending;cbn[ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.statements List.In];tauto).
 have[ConstType Default]:=ScalarNodeProjection.ScalarNodeProjection.constant_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)14680%num 64(zeros 64)(size_zeros 64)Constant.
 have ZDefault:is_zero(Store.acc 14680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Default zeros_is_zero.
 have RN31013:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 31013%num(@Eref VarOrder.T 22466%num)ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z31013:=ref_zero 31013%num 22466%num ltac:(rewrite Getter;exact(zeros_is_zero 64))RN31013.
 have EN30794:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30794%num(@Eprim_unop VarOrder.T(Uextr 7 0)(@Eref VarOrder.T 31013%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z30794:=extract_zero 30794%num 31013%num 7 Z31013 EN30794.
 have RN30789:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30789%num(@Eref VarOrder.T 22466%num)ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z30789:=ref_zero 30789%num 22466%num ltac:(rewrite Getter;exact(zeros_is_zero 64))RN30789.
 have EN30586:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30586%num(@Eprim_unop VarOrder.T(Uextr 15 0)(@Eref VarOrder.T 30789%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z30586:=extract_zero 30586%num 30789%num 15 Z30789 EN30586.
 have RN30540:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30540%num(@Eref VarOrder.T 22466%num)ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z30540:=ref_zero 30540%num 22466%num ltac:(rewrite Getter;exact(zeros_is_zero 64))RN30540.
 have EN30337:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30337%num(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 30540%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z30337:=extract_zero 30337%num 30540%num 31 Z30540 EN30337.
 have RN28340:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28340%num(@Eref VarOrder.T 22466%num)ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z28340:=ref_zero 28340%num 22466%num ltac:(rewrite Getter;exact(zeros_is_zero 64))RN28340.
 have EN28137:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28137%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 28340%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z28137:=extract_zero 28137%num 28340%num 63 Z28340 EN28137.
 have Node30545:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30545%num(@Emux VarOrder.T(@Eref VarOrder.T 30795%num)(@Eref VarOrder.T 30794%num)(@Eref VarOrder.T 14680%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z30545:=mux_zero 30545%num 30795%num 30794%num 14680%num ltac:(destruct(is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact ZDefault|exact Z30794])Node30545.
 have IN30546:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30546%num(@Emux VarOrder.T(@Eref VarOrder.T 30587%num)(@Eref VarOrder.T 30586%num)(@Eref VarOrder.T 30545%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z30546:=mux_zero 30546%num 30587%num 30586%num 30545%num ltac:(destruct(is_zero(Store.acc 30587%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z30545|exact Z30586])IN30546.
 have N30296:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30296%num(@Emux VarOrder.T(@Eref VarOrder.T 30547%num)(@Eref VarOrder.T 30546%num)(@Eref VarOrder.T 30545%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z30296:=mux_zero 30296%num 30547%num 30546%num 30545%num ltac:(destruct(is_zero(Store.acc 30547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z30545|exact Z30546])N30296.
 have IN30297:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30297%num(@Emux VarOrder.T(@Eref VarOrder.T 30338%num)(@Eref VarOrder.T 30337%num)(@Eref VarOrder.T 30296%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z30297:=mux_zero 30297%num 30338%num 30337%num 30296%num ltac:(destruct(is_zero(Store.acc 30338%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z30296|exact Z30337])IN30297.
 have N28096:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28096%num(@Emux VarOrder.T(@Eref VarOrder.T 30298%num)(@Eref VarOrder.T 30297%num)(@Eref VarOrder.T 30296%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z28096:=mux_zero 28096%num 30298%num 30297%num 30296%num ltac:(destruct(is_zero(Store.acc 30298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z30296|exact Z30297])N28096.
 have IN28097:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28097%num(@Emux VarOrder.T(@Eref VarOrder.T 28138%num)(@Eref VarOrder.T 28137%num)(@Eref VarOrder.T 28096%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Z28097:=mux_zero 28097%num 28138%num 28137%num 28096%num ltac:(destruct(is_zero(Store.acc 28138%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z28096|exact Z28137])IN28097.
 have N27560:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 27560%num(@Emux VarOrder.T(@Eref VarOrder.T 28098%num)(@Eref VarOrder.T 28097%num)(@Eref VarOrder.T 28096%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z27560:=mux_zero 27560%num 28098%num 28097%num 28096%num ltac:(destruct(is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z28096|exact Z28097])N27560.
 have G27562:is_zero(Store.acc 27562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 4)). left;reflexivity. }
 have N26842:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 26842%num(@Emux VarOrder.T(@Eref VarOrder.T 27562%num)(@Eref VarOrder.T 27561%num)(@Eref VarOrder.T 27560%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z26842:=mux_zero 26842%num 27562%num 27561%num 27560%num ltac:(rewrite G27562;exact Z27560)N26842.
 have G26844:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 5)). do 1 right;left;reflexivity. }
 have N24547:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 24547%num(@Emux VarOrder.T(@Eref VarOrder.T 26844%num)(@Eref VarOrder.T 26843%num)(@Eref VarOrder.T 26842%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z24547:=mux_zero 24547%num 26844%num 26843%num 26842%num ltac:(rewrite G26844;exact Z26842)N24547.
 have G24549:is_zero(Store.acc 24549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 6)). do 2 right;left;reflexivity. }
 have N23903:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 23903%num(@Emux VarOrder.T(@Eref VarOrder.T 24549%num)(@Eref VarOrder.T 24548%num)(@Eref VarOrder.T 24547%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z23903:=mux_zero 23903%num 24549%num 24548%num 24547%num ltac:(rewrite G24549;exact Z24547)N23903.
 have G23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(Compressed(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 7)). do 3 right;left;reflexivity. }
 have N14681:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14681%num(@Emux VarOrder.T(@Eref VarOrder.T 23905%num)(@Eref VarOrder.T 23904%num)(@Eref VarOrder.T 23903%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z14681:=mux_zero 14681%num 23905%num 23904%num 23903%num ltac:(rewrite G23905;exact Z23903)N14681.
 have LastMux:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14542%num(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T 14681%num)(@Eref VarOrder.T 14680%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have LastZero:=mux_zero 14542%num 9772%num 14681%num 14680%num ltac:(destruct(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact ZDefault|exact Z14681])LastMux.
 have Ref:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10269%num(@Eref VarOrder.T 14542%num)ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have ZRef:=ref_zero 10269%num 14542%num LastZero Ref.
 have Wire:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 10051%num(@Eref VarOrder.T 10269%num)ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have ZWire:=connection_zero 10051%num 10269%num ZRef Wire.
 have Out:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9123%num(@Eref VarOrder.T 10051%num)ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have ZOut:=connection_zero 9123%num 10051%num ZWire Out.
 have Typ:=ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wire_type choices phase previous inputs states view 9123%num 64 ltac:(cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wires List.In];tauto).
 have Fitted:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9123%num 10051%num 64 ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto)Typ.
 have Width:size(Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64.
 { rewrite Fitted ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Result:=is_zero_zeros ZOut. rewrite Width in Result. exact Result.
Qed.
End Actual.
Print Assumptions actual_normal_zero.
End ReferenceMemoryZeroStoreValues.
