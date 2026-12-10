From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MemoryQueueReferenceCountStep EXMemoryReportQueueHistory MemoryQueueHistory MemoryQueueOrder.
Module MemoryQueueExactCapacity.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma physical_depth_two q state:
 size(MemoryQueueHistory.MemoryQueueHistory.next_contents q state)<=2.
Proof.
 unfold MemoryQueueHistory.MemoryQueueHistory.next_contents,MemoryQueueOrder.MemoryQueueOrder.contents.
 case:(MemoryQueueOccupancy.MemoryQueueOccupancy.empty _ _ _);first reflexivity.
 case:(MemoryQueueOccupancy.MemoryQueueOccupancy.full _ _ _);reflexivity.
Qed.
Theorem history_depth_two q choices k states tokens stores entry labels:
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k states tokens stores entry labels ->size labels<=2.
Proof.
 move=>History.
 have[state[Root[Widths Present]]]:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.actual_labelled_widths q choices k states tokens stores entry labels History.
 have Length:=f_equal(@size bits)Widths.
 unfold EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.widths in Length. rewrite !seq.size_map in Length.
 rewrite -Length. exact(physical_depth_two q state).
Qed.
Theorem input_acceptance_by_label_count q choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) k tokens stores entry labels:
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k s0 tokens stores entry labels ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=(size labels<2).
Proof.
 move=>History Input.
 have[e[d[f[iv[Ve[Vd[Vf[Vi[Size Enqueue]]]]]]]]]:=@MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.labelled_current_occupancy q choices p0 p1 older i0 s0 i1 s1 before after k tokens stores entry labels History.
 have One:iv=true.
 { have Equal:[::iv]=[::true] :=Logic.eq_trans(Logic.eq_sym Vi)Input. injection Equal as Equal. exact Equal. }
 rewrite Enqueue One Size. unfold MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.occupancy_length,MemoryQueueOccupancy.MemoryQueueOccupancy.empty,MemoryQueueOccupancy.MemoryQueueOccupancy.full.
 destruct e,d,f;reflexivity.
Qed.
Theorem input_next_labels q choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) k tokens stores entry labels next_entry:
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k s0 tokens stores entry labels ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] ->
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))next_entry labels=
 if MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) then
 (if MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))then behead labels else labels)++(if size labels<2 then[::next_entry]else[::]) else[::].
Proof.
 move=>History Input.
 have Accepted:=input_acceptance_by_label_count q choices p0 p1 older i0 s0 i1 s1 before after k tokens stores entry labels History Input.
 unfold EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels. rewrite Accepted. reflexivity.
Qed.
Print Assumptions history_depth_two.
Print Assumptions input_acceptance_by_label_count.
Print Assumptions input_next_labels.
End MemoryQueueExactCapacity.
