From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportQueueStoreAddress MemoryQueueReaderHead MemoryQueueCheckerHead.
Module EXMemoryReportQueueOrderedStoreAddress.
Theorem nonempty_ordered_same_history_head choices k p0 p1 older i0 previous i1 states tokens stores entry labels enq deq full
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 states) :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k previous tokens stores entry labels ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices p1 1 [::lo_module_0] 0%num [::] previous i1 false=Some states ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::enq] ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::deq] ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::full] ->
 MemoryQueueOccupancy.MemoryQueueOccupancy.empty enq deq full=false ->
 exists captured tail,labels=Some captured::tail /\
 Store.acc(MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress))(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 EXMemoryReportQueueStoreAddress.EXMemoryReportQueueStoreAddress.captured_address_value captured.
Proof.
 move=> History Evaluate Ve Vd Vf Nonempty.
 have [old [Root [Widths Present]]]:=EXMemoryReportQueueStoreAddress.EXMemoryReportQueueStoreAddress.actual_labelled_addresses choices k previous tokens stores entry labels History.
 have Equal:old=ActualFlatEdgeView.ActualFlatEdgeView.view_state before.
 { rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)in Root. inversion Root;reflexivity. }
 subst old.
 have CE:=MemoryQueueHistory.MemoryQueueHistory.current_carry choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue).
 have CD:=MemoryQueueHistory.MemoryQueueHistory.current_carry choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue).
 have CF:=MemoryQueueHistory.MemoryQueueHistory.current_carry choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue).
 change(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))in CE.
 change(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))in CD.
 change(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))in CF.
 have Prior:MemoryQueueHistory.MemoryQueueHistory.next_contents MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)=MemoryQueueOrder.MemoryQueueOrder.contents enq deq full
 (MemoryQueueContentsEdge.MemoryQueueContentsEdge.tuple MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue(MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)).
 { unfold MemoryQueueHistory.MemoryQueueHistory.next_contents. rewrite -CE -CD -CF Ve Vd Vf.
   unfold MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories. by rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root before). }
 have [tail Head]:=MemoryQueueReaderHead.MemoryQueueReaderHead.nonempty_actual_head MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices p1 previous i1 states after enq deq full Evaluate Vd Nonempty.
 rewrite Prior Head in Widths. unfold EXMemoryReportQueueStoreAddress.EXMemoryReportQueueStoreAddress.addresses in Widths.
 destruct labels as [|label labels];first discriminate Widths.
 inversion Present as [|ignored rest First Rest];subst.
 destruct First as [captured At]. subst label.
 have Width:=f_equal(fun words:seq bits=>head [::] words)Widths.
 cbn [map head] in Width.
 exists captured,labels. split;first reflexivity.
 have Checker:=MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_from_reader after(MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress).
 change(Store.acc(data(MemoryQueueReaderView.MemoryQueueReaderView.port MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress))(ActualRegisterLane.ActualRegisterLane.lane_store after)=EXMemoryReportQueueStoreAddress.EXMemoryReportQueueStoreAddress.captured_address_value captured)in Width.
 rewrite Checker Width. unfold EXMemoryReportQueueStoreAddress.EXMemoryReportQueueStoreAddress.captured_address_value,DUTMemoryReportAddressRoute.DUTMemoryReportAddressRoute.address_format. by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions nonempty_ordered_same_history_head.
End EXMemoryReportQueueOrderedStoreAddress.
