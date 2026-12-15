From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportQueueOrderedHead MemoryQueueReferenceCountStep MemoryQueueExactCapacity.
Module EXMemoryFIFOReadyOrder.









Definition checker_width q store:=Store.acc
 (MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q))store.
Definition captured_width captured:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured).
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
(* The actual reader/checker observes the OLD queue head, including an edge
   that simultaneously accepts a fresh backend receipt. No reference address
   or result equality is assumed here. *)
Theorem ready_consumes_actual_old_head q choices k previous i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 tokens stores entry labels:
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k s0 tokens stores entry labels ->
 labels<>[::] ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=true ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true ->
 exists captured tail,
 labels=Some captured::tail /\ checker_width q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=captured_width captured /\
 NutProof.MemoryQueueHistory.MemoryQueueHistory.dequeue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true /\
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k.+1 s1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores)
 (NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens entry)
 (tail++(if NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))then[::NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens entry]else[::])).
Proof.
 move=>History Nonempty Run Ready Normal.
 have[e[d[f[iv[Ve[Vd[Vf[Vi[Size Enqueue]]]]]]]]]:=@NutProof.MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.labelled_current_occupancy q choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i0 s0 i1 s1 before after k tokens stores entry labels History.
 have NotEmpty:NutProof.MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f=false.
 { case Empty:(NutProof.MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f);last reflexivity.
   unfold NutProof.MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.occupancy_length in Size. rewrite Empty in Size.
   destruct labels as[|label rest].
   - exfalso. apply Nonempty. reflexivity.
   - discriminate Size. }
 have[captured[tail[Labels Width]]]:=EXMemoryReportQueueOrderedHead.EXMemoryReportQueueOrderedHead.nonempty_ordered_same_history_head q choices k(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i0 s0 i1 s1 tokens stores entry labels e d f before after History Run Ve Vd Vf NotEmpty.
 have Dequeue:=NutProof.MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.labelled_reference_dequeues q choices k(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i0 s0 i1 s1 tokens stores entry labels before after History Nonempty Ready.
 have Next:=NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history_next q choices k previous i0 s0 i1 s1 tokens stores entry labels before after History Run.
 rewrite /NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels Normal Dequeue Labels in Next.
 exists captured,tail. exact(conj Labels(conj Width(conj Dequeue Next))).
Qed.
(* If an accepted receipt is behind one older receipt, the older receipt is
   consumed first. Depth two forces input rejection on this full edge; the
   retained receipt becomes the exact singleton successor queue. *)
Theorem two_queued_ready_exposes_second q choices k previous i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 tokens stores entry predecessor retained:
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k s0 tokens stores entry[::Some predecessor;Some retained] ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=true ->
 NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true ->
 checker_width q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=captured_width predecessor /\
 NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=false /\
 NutProof.MemoryQueueHistory.MemoryQueueHistory.dequeue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=true /\
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k.+1 s1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores)
 (NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens entry)[::Some retained].
Proof.
 move=>History Run Ready Normal.
 have[e[d[f[iv[Ve[Vd[Vf[Vi[Size Enqueue]]]]]]]]]:=@NutProof.MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.labelled_current_occupancy q choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)previous i0 s0 i1 s1 before after k tokens stores entry[::Some predecessor;Some retained]History.
 have Full:NutProof.MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f=true.
 { destruct e,d,f;vm_compute in Size |- *;try reflexivity;discriminate Size. }
 have NoEnqueue:NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=false by rewrite Enqueue Full.
 have[captured[tail[Labels[Width[Dequeue Next]]]]]:=ready_consumes_actual_old_head q choices k previous i0 s0 i1 s1 before after tokens stores entry[::Some predecessor;Some retained]History ltac:(discriminate)Run Ready Normal.
 injection Labels as Same Tail. subst captured tail.
 rewrite NoEnqueue cats0 in Next.
 exact(conj Width(conj NoEnqueue(conj Dequeue Next))).
Qed.
(* Two successive real reference-ready edges consume the two FIFO positions
   in order, with the exact intervening history supplied by the circuit. *)
Theorem two_ready_checker_order q choices k previous i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)
 tokens stores entry predecessor retained:
 NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.history q choices k s0 tokens stores entry[::Some predecessor;Some retained] ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 NutProof.MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=true -> NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=true ->
 NutProof.MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2)=true -> NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v2))=true ->
 checker_width q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=captured_width predecessor /\
 checker_width q(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2)=captured_width retained /\
 NutProof.MemoryQueueHistory.MemoryQueueHistory.dequeue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=true /\
 NutProof.MemoryQueueHistory.MemoryQueueHistory.dequeue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of q(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v2))=true.
Proof.
 move=>History Run1 Run2 Ready1 Normal1 Ready2 Normal2.
 have[Width1[NoEnqueue[Dequeue1 Next]]]:=two_queued_ready_exposes_second q choices k previous i0 s0 i1 s1 v0 v1 tokens stores entry predecessor retained History Run1 Ready1 Normal1.
 have[captured[tail[Labels[Width2[Dequeue2 Last]]]]]:=ready_consumes_actual_old_head q choices k.+1 s0 i1 s1 i2 s2 v1 v2 _ _ _[::Some retained]Next ltac:(discriminate)Run2 Ready2 Normal2.
 injection Labels as Same Tail. subst captured tail.
 exact(conj Width1(conj Width2(conj Dequeue1 Dequeue2))).
Qed.
Print Assumptions ready_consumes_actual_old_head.
Print Assumptions two_queued_ready_exposes_second.
Print Assumptions two_ready_checker_order.
End EXMemoryFIFOReadyOrder.
