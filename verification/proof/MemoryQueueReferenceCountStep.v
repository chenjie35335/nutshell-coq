From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MemoryQueueReferenceDequeue.
Module MemoryQueueReferenceCountStep.
Definition occupancy_length e d f :=
 if MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f then 0
 else if MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f then 2 else 1.
Definition actual_full q (store:Store.t) := MemoryQueueOccupancy.MemoryQueueOccupancy.full
 (lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)store))
 (lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q)store))
 (lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q)store)).
Lemma advance_labels_size ev entry labels :
 size(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels ev entry labels)=
 if MemoryQueueHistory.MemoryQueueHistory.normal ev then
 (size(if MemoryQueueHistory.MemoryQueueHistory.dequeue ev then behead labels else labels)+
 (if MemoryQueueHistory.MemoryQueueHistory.enqueue ev then 1 else 0))%nat else 0.
Proof.
 destruct ev as[normal enqueue dequeue payload]. destruct normal,enqueue;
 cbn[EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels MemoryQueueHistory.MemoryQueueHistory.normal MemoryQueueHistory.MemoryQueueHistory.enqueue MemoryQueueHistory.MemoryQueueHistory.dequeue];
 rewrite ?seq.size_cat;reflexivity.
Qed.
Lemma bit_lsb (b:bool):lsb [::b]=b.
Proof. exact(lsb_joinlsb b [::]). Qed.
Section Actual.
Context (q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)
 {choices p0 p1 older i0 previous i1 states}
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 states).
Theorem actual_controls : exists e d f iv,
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::e] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::d] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::f] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::iv] /\
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 (negb(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f)&&iv) /\
 MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 (MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)&&negb(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f)).
Proof.
 have[e Ve]:=MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane q).
 have[d Vd]:=MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q).
 have[f Vf]:=MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 previous i1 states before after(MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q).
 have[iv Vi]:=MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit after(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(MemoryQueueControlEdge.MemoryQueueControlEdge.input_source q)
 ltac:(destruct q;cbn[MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid MemoryQueueControlEdge.MemoryQueueControlEdge.input_source MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In];tauto)
 ltac:(destruct q;cbn[MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In];tauto).
 have[_[_[_[Enq[Deq Rest]]]]]:=MemoryQueueControlEdge.MemoryQueueControlEdge.combinational q choices p1 previous i1 states after e d f iv
 (MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after))Ve Vd Vf Vi
 (MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.output_ready after q).
 exists e,d,f,iv. split;first exact Ve. split;first exact Vd. split;first exact Vf. split;first exact Vi.
 split.
 - change(lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store after))=(negb(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f)&&iv)).
   rewrite Enq. reflexivity.
 - change(lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store after))=(MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)&&negb(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f))).
   rewrite Deq. reflexivity.
Qed.
Lemma not_ready_no_dequeue :
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)=false ->
 MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=false.
Proof.
 intros Ready. destruct actual_controls as[e[d[f[iv[Ve[Vd[Vf[Vi[Enq Deq]]]]]]]]].
 by rewrite Ready in Deq.
Qed.
Theorem reference_consumption_length k tokens stores entry labels :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k previous tokens stores entry labels ->
 size(if MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))then behead labels else labels)=
 if MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)then Nat.pred(size labels)else size labels.
Proof.
 intros History.
 case Ready:(MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)).
 - destruct labels as[|label tail].
   + destruct(MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)));reflexivity.
   + have Deq:=MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.labelled_reference_dequeues q choices k p0 p1 older i0 previous i1 states tokens stores entry(label::tail)before after History ltac:(discriminate)Ready.
     by rewrite Deq.
 - by rewrite(not_ready_no_dequeue Ready).
Qed.
Theorem label_count_step k tokens stores entry labels next_entry :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k previous tokens stores entry labels ->
 size(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))next_entry labels)=
 if MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) then
 ((if MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)then Nat.pred(size labels)else size labels)+
 (if MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))then 1 else 0))%nat else 0.
Proof.
 intros History. have Consumed:=reference_consumption_length k tokens stores entry labels History.
 rewrite advance_labels_size Consumed. reflexivity.
Qed.
Theorem labelled_current_occupancy k tokens stores entry labels :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k previous tokens stores entry labels ->
 exists e d f iv,
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::e] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::d] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::f] /\
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::iv] /\
 size labels=occupancy_length e d f /\
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 (negb(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f)&&iv).
Proof.
 intros History.
 destruct actual_controls as[e[d[f[iv[Ve[Vd[Vf[Vi[Enq Deq]]]]]]]]].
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
 rewrite -CE -CD -CF Ve Vd Vf in Widths. rewrite !bit_lsb in Widths.
 have Length:=f_equal(@size bits)Widths. rewrite !seq.size_map in Length.
 have Size:size labels=occupancy_length e d f.
 { rewrite -Length. unfold occupancy_length,MemoryQueueOrder.MemoryQueueOrder.contents.
   destruct(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f);first reflexivity.
   destruct(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f);reflexivity. }
 exists e,d,f,iv. exact(conj Ve(conj Vd(conj Vf(conj Vi(conj Size Enq))))).
Qed.
Theorem one_label_not_full k tokens stores entry labels :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k previous tokens stores entry labels ->
 size labels<=1 ->actual_full q(ActualRegisterLane.ActualRegisterLane.lane_store after)=false.
Proof.
 intros History Bound.
 destruct(labelled_current_occupancy k tokens stores entry labels History)as[e[d[f[iv[Ve[Vd[Vf[Vi[Size Enq]]]]]]]]].
 unfold actual_full. rewrite Ve Vd Vf !bit_lsb.
 have Small:occupancy_length e d f<=1 by rewrite -Size.
 destruct e,d,f;try reflexivity;discriminate Small.
Qed.
Theorem one_label_enqueue_matches_input k tokens stores entry labels :
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k previous tokens stores entry labels ->
 size labels<=1 ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 lsb(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 intros History Bound.
 destruct(labelled_current_occupancy k tokens stores entry labels History)as[e[d[f[iv[Ve[Vd[Vf[Vi[Size Enq]]]]]]]]].
 have Full:=one_label_not_full k tokens stores entry labels History Bound.
 unfold actual_full in Full. rewrite Ve Vd Vf !bit_lsb in Full.
 change(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f=false)in Full.
 by rewrite Enq Full Vi.
Qed.
End Actual.
Print Assumptions label_count_step.
Print Assumptions one_label_not_full.
Print Assumptions one_label_enqueue_matches_input.
End MemoryQueueReferenceCountStep.
