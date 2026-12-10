From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryRequestPipelineRegisters DUTMemoryRequestPipelineReturnActual.
Module DUTMemoryRequestPipelineReturnStep.
Lemma drive_shape l : DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_body l = @Emux VarOrder.T (@Eref VarOrder.T 3623%num) (@Econst VarOrder.T (Fuint(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l))(zeros(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l))) (@Eref VarOrder.T (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node l)).
Proof. destruct l; reflexivity. Qed.
Theorem next_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) l :
 TE.vtyp(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node l)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l) ->
 Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 if is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) then
 LoCircuit.LoCircuit.fit(Fuint(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l))(Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node l)(ActualRegisterLane.ActualRegisterLane.lane_store view)) else zeros(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l).
Proof.
 move=> Typ.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.clock l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_prefix l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_suffix l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_prefix l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_suffix l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_body l)
 (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_split l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_split l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg_member l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_before l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_after l)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_after l).
 have Free:LoFormalExpr.LoFormalExpr.invalid_free(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_body l)=true by destruct l.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value (DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.drive_body l) choices phase [::](LoFormalExpr.LoFormalExpr.ConnectionBody(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg l))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Free) in Value.
 rewrite drive_shape ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite Typ !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn in Value. rewrite ?Nat.max_id ?maxnn ?size_zeros -?subnE ?subnn ?zext0 in Value.
 have Same:=Some_inj Value. rewrite -Same in Next. rewrite Next.
 destruct(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 destruct l;reflexivity.
Qed.
Print Assumptions next_value.
Theorem clocked_return_no_hit choices p0 phase older old_inputs previous edge_inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older old_inputs previous)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 4 ->
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> NoHit Returned.
 have NeedWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 phase older old_inputs previous edge_inputs states before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
 have OutWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 phase older old_inputs previous edge_inputs states before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
 have WalkWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 phase older old_inputs previous edge_inputs states before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
 have[a[b[c Mode]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.three_bits _ WalkWidth.
 have[Raw _]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view a b c NeedWidth OutWidth Mode.
 have RawSize:size(Store.acc 4297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Raw.
 have Next:=next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ RawSize)in Next.
 have Raw4:Store.acc 4297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4.
 { case Reset:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;rewrite Next in Returned.
   - exact Returned.
   - discriminate Returned. }
 have[Load Store]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_raw_return_no_hit choices p0 phase older old_inputs previous edge_inputs states before view NoHit Raw4.
 have NextLoad:=next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view).
 have NextStore:=next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in NextLoad, NextStore.
 rewrite NextLoad NextStore Load Store.
 by case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions clocked_return_no_hit.
Theorem current_return_no_hit choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3 4 ->
 Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=> NoHit Returned.
 rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState)in Returned.
 rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault).
 rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault).
 exact(clocked_return_no_hit choices p0 p1 older i0 s0 i1 s1 before view NoHit Returned).
Qed.
Print Assumptions current_return_no_hit.
End DUTMemoryRequestPipelineReturnStep.
