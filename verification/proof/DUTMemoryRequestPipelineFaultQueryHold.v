From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryRequestPipelineNextFault DUTMemoryRequestPipelineFrame DUTMemoryRequestPipelineTransition DUTMemoryRequestPipelineControl.
Module DUTMemoryRequestPipelineFaultQueryHold.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.member_pending;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.statements List.In];tauto.
Ltac typ:=apply DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wire_type;cbn[DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires List.In];tauto.
Theorem next_fault_blocks_query:
 (Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] \/Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) ->
 Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Fault.
 have Raw:=DUTMemoryRequestPipelineNextFault.DUTMemoryRequestPipelineNextFault.next_fault_raw view Fault.
 have Ready:=DUTMemoryRequestPipelineFaultBlocksCapture.DUTMemoryRequestPipelineFaultBlocksCapture.fault_blocks_ready view(or_intror Raw).
 have T106:TE.vtyp 106%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T3713:TE.vtyp 3713%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T3730:TE.vtyp 3730%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type;cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. }
 have T3626:TE.vtyp 3626%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.node_type;cbn[DUTMemoryRequestPipelineControlTypes.DUTMemoryRequestPipelineControlTypes.targets List.In];tauto. }
 have N3730:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3730%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 106%num)(@Eref VarOrder.T 3713%num))ltac:(member).
 have N3729:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3729%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3730%num)(@Eref VarOrder.T 3626%num))ltac:(member).
 have Fire:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3730%num 106%num 3713%num T106 T3713(or_intror Ready)N3730.
 exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3729%num 3730%num 3626%num T3730 T3626(or_introl Fire)N3729).
Qed.
End Actual.
Theorem current_fault_live_query_holds choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 (Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] \/Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true]) ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Fault Active.
 rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault)
 (DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault)in Fault.
 have Capture:=next_fault_blocks_query view Fault.
 have Width:size(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { rewrite(DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.current_carry choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query).
   exact(DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_width_one before). }
 have Next:=DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_state view Width.
 unfold DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3565,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3727,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3728,DUTMemoryRequestPipelineTransitionView.DUTMemoryRequestPipelineTransitionView.value_3566 in Next.
 rewrite Capture in Next.
 have Carry:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query.
 rewrite Carry Next in Active.
 rewrite Carry Next.
 destruct(is_zero(Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 76%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
 (is_zero(Store.acc 3731%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn in Active |- *;try discriminate Active;reflexivity.
Qed.
Print Assumptions current_fault_live_query_holds.
End DUTMemoryRequestPipelineFaultQueryHold.
