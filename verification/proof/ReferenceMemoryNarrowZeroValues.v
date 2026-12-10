From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMemoryZeroWriteInstruction ReferenceMemoryZeroWriteBindings ReferenceSBDataSelectionBindings MscratchWriteOwnerZero ScalarNodeProjection ParameterizedRFTransitionCone.
From NutProof Require ReferenceMemoryZeroWriteValues ReferenceMemoryZeroStoreBindings ReferenceMemoryZeroStoreInstruction ReferenceMemoryStoreMaskDisjoint.
Module ReferenceMemoryNarrowZeroValues.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_half_zero:
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 30586%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Pattern Byte.
 have Constant:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14680%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(apply ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.member_pending;cbn[ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.statements List.In];tauto).
 have[ConstType Default]:=ScalarNodeProjection.ScalarNodeProjection.constant_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)14680%num 64(zeros 64)(size_zeros 64)Constant.
 have ZDefault:is_zero(Store.acc 14680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Default zeros_is_zero.
 have[Member[Mask Literal]]:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptors 1(erefl true).
 have G30795:is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 0)Member).
 - left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G30298:is_zero(Store.acc 30298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 2)Member).
 - do 2 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G28098:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 3)Member).
 - do 3 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G27562:is_zero(Store.acc 27562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 4)Member).
 - do 4 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G26844:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 5)Member).
 - do 5 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G24549:is_zero(Store.acc 24549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 6)Member).
 - do 6 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 1)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 7)Member).
 - do 7 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have Node30545:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30545%num(@Emux VarOrder.T(@Eref VarOrder.T 30795%num)(@Eref VarOrder.T 30794%num)(@Eref VarOrder.T 14680%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z30545:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 30545%num 30795%num 30794%num 14680%num ltac:(rewrite G30795;exact ZDefault)Node30545.
 have Inner:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30546%num(@Emux VarOrder.T(@Eref VarOrder.T 30587%num)(@Eref VarOrder.T 30586%num)(@Eref VarOrder.T 30545%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have ZInner:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 30546%num 30587%num 30586%num 30545%num ltac:(destruct(is_zero(Store.acc 30587%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z30545|exact Byte])Inner.
 have N30296:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30296%num(@Emux VarOrder.T(@Eref VarOrder.T 30547%num)(@Eref VarOrder.T 30546%num)(@Eref VarOrder.T 30545%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z30296:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 30296%num 30547%num 30546%num 30545%num ltac:(destruct(is_zero(Store.acc 30547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z30545|exact ZInner])N30296.
 have N28096:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28096%num(@Emux VarOrder.T(@Eref VarOrder.T 30298%num)(@Eref VarOrder.T 30297%num)(@Eref VarOrder.T 30296%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z28096:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 28096%num 30298%num 30297%num 30296%num ltac:(rewrite G30298;exact Z30296)N28096.
 have N27560:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 27560%num(@Emux VarOrder.T(@Eref VarOrder.T 28098%num)(@Eref VarOrder.T 28097%num)(@Eref VarOrder.T 28096%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z27560:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 27560%num 28098%num 28097%num 28096%num ltac:(rewrite G28098;exact Z28096)N27560.
 have N26842:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 26842%num(@Emux VarOrder.T(@Eref VarOrder.T 27562%num)(@Eref VarOrder.T 27561%num)(@Eref VarOrder.T 27560%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z26842:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 26842%num 27562%num 27561%num 27560%num ltac:(rewrite G27562;exact Z27560)N26842.
 have N24547:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 24547%num(@Emux VarOrder.T(@Eref VarOrder.T 26844%num)(@Eref VarOrder.T 26843%num)(@Eref VarOrder.T 26842%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z24547:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 24547%num 26844%num 26843%num 26842%num ltac:(rewrite G26844;exact Z26842)N24547.
 have N23903:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 23903%num(@Emux VarOrder.T(@Eref VarOrder.T 24549%num)(@Eref VarOrder.T 24548%num)(@Eref VarOrder.T 24547%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z23903:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 23903%num 24549%num 24548%num 24547%num ltac:(rewrite G24549;exact Z24547)N23903.
 have N14681:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14681%num(@Emux VarOrder.T(@Eref VarOrder.T 23905%num)(@Eref VarOrder.T 23904%num)(@Eref VarOrder.T 23903%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z14681:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14681%num 23905%num 23904%num 23903%num ltac:(rewrite G23905;exact Z23903)N14681.
 have LastMux:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14542%num(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T 14681%num)(@Eref VarOrder.T 14680%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have LastZero:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14542%num 9772%num 14681%num 14680%num ltac:(destruct(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact ZDefault|exact Z14681])LastMux.
 have Ref:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10269%num(@Eref VarOrder.T 14542%num)ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have ZRef:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 10269%num 14542%num LastZero Ref.
 have Wire:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 10051%num(@Eref VarOrder.T 10269%num)ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have ZWire:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 10051%num 10269%num ZRef Wire.
 have Out:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9123%num(@Eref VarOrder.T 10051%num)ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have ZOut:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9123%num 10051%num ZWire Out.
 have Typ:=ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wire_type choices phase previous inputs states view 9123%num 64 ltac:(cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wires List.In];tauto).
 have Fitted:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9123%num 10051%num 64 ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto)Typ.
 have Width:size(Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64.
 { rewrite Fitted ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Result:=is_zero_zeros ZOut. rewrite Width in Result. exact Result.
Qed.
Theorem actual_word_zero:
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 30337%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Pattern Byte.
 have Constant:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14680%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(apply ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.member_pending;cbn[ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.statements List.In];tauto).
 have[ConstType Default]:=ScalarNodeProjection.ScalarNodeProjection.constant_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)14680%num 64(zeros 64)(size_zeros 64)Constant.
 have ZDefault:is_zero(Store.acc 14680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Default zeros_is_zero.
 have[Member[Mask Literal]]:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptors 2(erefl true).
 have G30795:is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 0)Member).
 - left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G30547:is_zero(Store.acc 30547%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 1)Member).
 - do 1 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G28098:is_zero(Store.acc 28098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 3)Member).
 - do 3 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G27562:is_zero(Store.acc 27562%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 4)Member).
 - do 4 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G26844:is_zero(Store.acc 26844%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 5)Member).
 - do 5 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G24549:is_zero(Store.acc 24549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 6)Member).
 - do 6 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have G23905:is_zero(Store.acc 23905%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 2)(nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 7)Member).
 - do 7 right;left;reflexivity.
 - vm_compute;reflexivity.
 - rewrite Mask Literal. exact Pattern. }
 have Node30545:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30545%num(@Emux VarOrder.T(@Eref VarOrder.T 30795%num)(@Eref VarOrder.T 30794%num)(@Eref VarOrder.T 14680%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z30545:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 30545%num 30795%num 30794%num 14680%num ltac:(rewrite G30795;exact ZDefault)Node30545.
 have N30296:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30296%num(@Emux VarOrder.T(@Eref VarOrder.T 30547%num)(@Eref VarOrder.T 30546%num)(@Eref VarOrder.T 30545%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z30296:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 30296%num 30547%num 30546%num 30545%num ltac:(rewrite G30547;exact Z30545)N30296.
 have Inner:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30297%num(@Emux VarOrder.T(@Eref VarOrder.T 30338%num)(@Eref VarOrder.T 30337%num)(@Eref VarOrder.T 30296%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have ZInner:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 30297%num 30338%num 30337%num 30296%num ltac:(destruct(is_zero(Store.acc 30338%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z30296|exact Byte])Inner.
 have N28096:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28096%num(@Emux VarOrder.T(@Eref VarOrder.T 30298%num)(@Eref VarOrder.T 30297%num)(@Eref VarOrder.T 30296%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z28096:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 28096%num 30298%num 30297%num 30296%num ltac:(destruct(is_zero(Store.acc 30298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Z30296|exact ZInner])N28096.
 have N27560:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 27560%num(@Emux VarOrder.T(@Eref VarOrder.T 28098%num)(@Eref VarOrder.T 28097%num)(@Eref VarOrder.T 28096%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z27560:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 27560%num 28098%num 28097%num 28096%num ltac:(rewrite G28098;exact Z28096)N27560.
 have N26842:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 26842%num(@Emux VarOrder.T(@Eref VarOrder.T 27562%num)(@Eref VarOrder.T 27561%num)(@Eref VarOrder.T 27560%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z26842:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 26842%num 27562%num 27561%num 27560%num ltac:(rewrite G27562;exact Z27560)N26842.
 have N24547:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 24547%num(@Emux VarOrder.T(@Eref VarOrder.T 26844%num)(@Eref VarOrder.T 26843%num)(@Eref VarOrder.T 26842%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z24547:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 24547%num 26844%num 26843%num 26842%num ltac:(rewrite G26844;exact Z26842)N24547.
 have N23903:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 23903%num(@Emux VarOrder.T(@Eref VarOrder.T 24549%num)(@Eref VarOrder.T 24548%num)(@Eref VarOrder.T 24547%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z23903:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 23903%num 24549%num 24548%num 24547%num ltac:(rewrite G24549;exact Z24547)N23903.
 have N14681:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14681%num(@Emux VarOrder.T(@Eref VarOrder.T 23905%num)(@Eref VarOrder.T 23904%num)(@Eref VarOrder.T 23903%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have Z14681:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14681%num 23905%num 23904%num 23903%num ltac:(rewrite G23905;exact Z23903)N14681.
 have LastMux:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14542%num(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T 14681%num)(@Eref VarOrder.T 14680%num))ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have LastZero:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 14542%num 9772%num 14681%num 14680%num ltac:(destruct(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact ZDefault|exact Z14681])LastMux.
 have Ref:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10269%num(@Eref VarOrder.T 14542%num)ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have ZRef:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 10269%num 14542%num LastZero Ref.
 have Wire:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 10051%num(@Eref VarOrder.T 10269%num)ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have ZWire:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 10051%num 10269%num ZRef Wire.
 have Out:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 9123%num(@Eref VarOrder.T 10051%num)ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto).
 have ZOut:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 9123%num 10051%num ZWire Out.
 have Typ:=ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wire_type choices phase previous inputs states view 9123%num 64 ltac:(cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.wires List.In];tauto).
 have Fitted:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9123%num 10051%num 64 ltac:(apply ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.member_pending;cbn[ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.statements List.In];tauto)Typ.
 have Width:size(Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64.
 { rewrite Fitted ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Result:=is_zero_zeros ZOut. rewrite Width in Result. exact Result.
Qed.
End Actual.
Print Assumptions actual_half_zero.
Print Assumptions actual_word_zero.
End ReferenceMemoryNarrowZeroValues.
