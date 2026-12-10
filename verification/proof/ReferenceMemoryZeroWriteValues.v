From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMemoryZeroWriteInstruction ReferenceMemoryZeroWriteBindings ReferenceSBDataSelectionBindings MscratchWriteOwnerZero ScalarNodeProjection ParameterizedRFTransitionCone.
Module ReferenceMemoryZeroWriteValues.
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
Theorem actual_byte_zero:
 ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 30794%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Pattern Byte.
 have Constant:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14680%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(apply ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.member_pending;cbn[ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.statements List.In];tauto).
 have[ConstType Default]:=ScalarNodeProjection.ScalarNodeProjection.constant_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)14680%num 64(zeros 64)(size_zeros 64)Constant.
 have ZDefault:is_zero(Store.acc 14680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Default zeros_is_zero.
 have Node30545:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30545%num(@Emux VarOrder.T(@Eref VarOrder.T 30795%num)(@Eref VarOrder.T 30794%num)(@Eref VarOrder.T 14680%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z30545:=mux_zero 30545%num 30795%num 30794%num 14680%num ltac:(destruct(is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact ZDefault|exact Byte])Node30545.
 have G30547:is_zero(Store.acc 30547%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { exact(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.other_store_guard_zero view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 1)Pattern ltac:(do 1 right;left;reflexivity)ltac:(discriminate)). }
 have N30296:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30296%num(@Emux VarOrder.T(@Eref VarOrder.T 30547%num)(@Eref VarOrder.T 30546%num)(@Eref VarOrder.T 30545%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z30296:=mux_zero 30296%num 30547%num 30546%num 30545%num ltac:(rewrite G30547;exact Z30545)N30296.
 have G30298:is_zero(Store.acc 30298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { exact(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.other_store_guard_zero view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 2)Pattern ltac:(do 2 right;left;reflexivity)ltac:(discriminate)). }
 have N28096:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28096%num(@Emux VarOrder.T(@Eref VarOrder.T 30298%num)(@Eref VarOrder.T 30297%num)(@Eref VarOrder.T 30296%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z28096:=mux_zero 28096%num 30298%num 30297%num 30296%num ltac:(rewrite G30298;exact Z30296)N28096.
 have G28098:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { exact(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.other_store_guard_zero view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 3)Pattern ltac:(do 3 right;left;reflexivity)ltac:(discriminate)). }
 have N27560:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 27560%num(@Emux VarOrder.T(@Eref VarOrder.T 28098%num)(@Eref VarOrder.T 28097%num)(@Eref VarOrder.T 28096%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z27560:=mux_zero 27560%num 28098%num 28097%num 28096%num ltac:(rewrite G28098;exact Z28096)N27560.
 have G27562:is_zero(Store.acc 27562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { exact(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.other_store_guard_zero view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 4)Pattern ltac:(do 4 right;left;reflexivity)ltac:(discriminate)). }
 have N26842:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 26842%num(@Emux VarOrder.T(@Eref VarOrder.T 27562%num)(@Eref VarOrder.T 27561%num)(@Eref VarOrder.T 27560%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z26842:=mux_zero 26842%num 27562%num 27561%num 27560%num ltac:(rewrite G27562;exact Z27560)N26842.
 have G26844:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { exact(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.other_store_guard_zero view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 5)Pattern ltac:(do 5 right;left;reflexivity)ltac:(discriminate)). }
 have N24547:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 24547%num(@Emux VarOrder.T(@Eref VarOrder.T 26844%num)(@Eref VarOrder.T 26843%num)(@Eref VarOrder.T 26842%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z24547:=mux_zero 24547%num 26844%num 26843%num 26842%num ltac:(rewrite G26844;exact Z26842)N24547.
 have G24549:is_zero(Store.acc 24549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { exact(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.other_store_guard_zero view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 6)Pattern ltac:(do 6 right;left;reflexivity)ltac:(discriminate)). }
 have N23903:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 23903%num(@Emux VarOrder.T(@Eref VarOrder.T 24549%num)(@Eref VarOrder.T 24548%num)(@Eref VarOrder.T 24547%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z23903:=mux_zero 23903%num 24549%num 24548%num 24547%num ltac:(rewrite G24549;exact Z24547)N23903.
 have G23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { exact(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.other_store_guard_zero view(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 7)Pattern ltac:(do 7 right;left;reflexivity)ltac:(discriminate)). }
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
Print Assumptions actual_byte_zero.
End ReferenceMemoryZeroWriteValues.
