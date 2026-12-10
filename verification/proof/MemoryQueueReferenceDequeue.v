From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MemoryQueueReferenceDequeueBindings EXMemoryReportQueueHistory MemoryQueueControlEdge MemoryQueueHistory EffectiveWriteIntent ImmediatePayloadNodeSemantics NutCoreValidIfEdgeTypes ReferenceRFSharedTypeCertificates.
Module MemoryQueueReferenceDequeue.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Ltac member := apply MemoryQueueReferenceDequeueBindings.MemoryQueueReferenceDequeueBindings.control_equation_pending;cbn[MemoryQueueReferenceDequeueBindings.MemoryQueueReferenceDequeueBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ : List.In (id,typ) MemoryQueueReferenceDequeueBindings.MemoryQueueReferenceDequeueBindings.fields -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intro Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=MemoryQueueReferenceDequeueBindings.MemoryQueueReferenceDequeueBindings.canonical_fields. unfold MemoryQueueReferenceDequeueBindings.MemoryQueueReferenceDequeueBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Ltac ftype := apply field_type;cbn[MemoryQueueReferenceDequeueBindings.MemoryQueueReferenceDequeueBindings.fields List.In];tauto.
Definition reference_valid(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(store:Store.t) := match q with MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=> ~~is_zero(Store.acc 8781%num store)|MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=> ~~is_zero(Store.acc 8774%num store)end.
Theorem output_ready q : Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof.
 destruct q.
 - have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8829%num (@Emux VarOrder.T(@Eref VarOrder.T 8781%num)(@Econst VarOrder.T(Fuint 1)[::true])(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
   have[_ Word]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 8829%num 8781%num 1 [::true][::false](erefl 1)(erefl 1)Eq.
   have First:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8830%num 8829%num 1 ltac:(member)ltac:(ftype).
   have Second:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9290%num 8830%num 1 ltac:(member)ltac:(ftype).
   change(Store.acc 9290%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))]).
   rewrite Second First Word. unfold ActualRegisterLane.ActualRegisterLane.lane_store. destruct(~~is_zero(Store.acc 8781%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity.
 - have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8817%num (@Emux VarOrder.T(@Eref VarOrder.T 8774%num)(@Econst VarOrder.T(Fuint 1)[::true])(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
   have[_ Word]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 8817%num 8774%num 1 [::true][::false](erefl 1)(erefl 1)Eq.
   have First:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8818%num 8817%num 1 ltac:(member)ltac:(ftype).
   have Second:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9207%num 8818%num 1 ltac:(member)ltac:(ftype).
   change(Store.acc 9207%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))]).
   rewrite Second First Word. unfold ActualRegisterLane.ActualRegisterLane.lane_store. destruct(~~is_zero(Store.acc 8774%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity.
Qed.
End Actual.
Theorem labelled_reference_dequeues q choices k p0 p1 older i0 previous i1 states tokens stores entry labels
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 states) :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k previous tokens stores entry labels ->labels<>[::] ->
 reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)=true ->
 MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true.
Proof.
 move=>History Labels Ready.
 have[e Ve]:=MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane q).
 have[d Vd]:=MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q).
 have[f Vf]:=MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q).
 have[iv Vi]:=MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit after(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(MemoryQueueControlEdge.MemoryQueueControlEdge.input_source q)
 ltac:(destruct q;cbn[MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid MemoryQueueControlEdge.MemoryQueueControlEdge.input_source MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In];tauto)
 ltac:(destruct q;cbn[MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In];tauto).
 have[old[Root[Widths Present]]]:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.actual_labelled_widths q choices k previous tokens stores entry labels History.
 have Same:old=ActualFlatEdgeView.ActualFlatEdgeView.view_state before.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root before. rewrite Root in Other. exact(Some_inj Other). }
 subst old.
 have CE:=MemoryQueueHistory.MemoryQueueHistory.current_carry choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane q).
 have CD:=MemoryQueueHistory.MemoryQueueHistory.current_carry choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q).
 have CF:=MemoryQueueHistory.MemoryQueueHistory.current_carry choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q).
 change(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))in CE.
 change(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))in CD.
 change(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))in CF.
 unfold EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.widths,MemoryQueueHistory.MemoryQueueHistory.next_contents in Widths.
 rewrite -CE -CD -CF Ve Vd Vf in Widths. cbn[lsb splitlsb split_head]in Widths.
 have Nonempty:MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f=false.
 { case Empty:(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f);last reflexivity.
   unfold MemoryQueueOrder.MemoryQueueOrder.contents in Widths. rewrite Empty in Widths. cbn in Widths.
   destruct labels;[contradiction Labels;reflexivity|discriminate Widths]. }
 have[_[_[_[_[Fire Rest]]]]]:=MemoryQueueControlEdge.MemoryQueueControlEdge.combinational q choices p1 previous i1 states after e d f iv (reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after))Ve Vd Vf Vi(output_ready after q).
 unfold MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire in Fire. rewrite Ready Nonempty in Fire.
 change(lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store after))=true). rewrite Fire. reflexivity.
Qed.
Print Assumptions output_ready.
Print Assumptions labelled_reference_dequeues.
End MemoryQueueReferenceDequeue.
