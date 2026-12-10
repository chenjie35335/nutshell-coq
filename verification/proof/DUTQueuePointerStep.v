From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueueHeadActual DUTQueueDequeueOutputs DUTQueuePointerRegisters QueueRingActualControlAlgebra.
Module DUTQueuePointerStep.
Definition control_view te store head tail v0 v1 r0 r1 flush :=
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail) v0 v1) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail) v0 v1) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (DUTQueueHeadControl.DUTQueueHeadControl.targets head v0 v1 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail && (v0 || v1)) flush) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (DUTQueueDequeueControl.DUTQueueDequeueControl.frontier head tail r0 r1 flush) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (DUTQueueDequeueControl.DUTQueueDequeueControl.targets head tail r0 r1 flush).
Lemma pointer_word clear flush pointer delta :
 (if clear then from_nat 2 (if flush then 0 else Nat.modulo (pointer+delta) 4) else [::false;false])=
 from_nat 2 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next (~~clear) flush pointer delta).
Proof. destruct clear,flush; reflexivity. Qed.
Lemma fit_word value : LoCircuit.LoCircuit.fit (Fuint 2) (from_nat 2 value)=from_nat 2 value.
Proof. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. apply size_from_nat. Qed.
Theorem actual_control choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store after in
 exists v0 v1 r0 r1 flush, control_view (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store
 (to_nat (Store.acc (314%num) store)) (to_nat (Store.acc (312%num) store)) v0 v1 r0 r1 flush.
Proof.
 cbn zeta.
 have [v0 [v1 [flush [Input [Enqueue [Head Flush]]]]]]:=DUTQueueHeadActual.DUTQueueHeadActual.actual_outputs _ _ _ _ _ _ _ _ before after.
 have [r0 [r1 [other_flush [Dequeue Tail]]]]:=DUTQueueDequeueOutputs.DUTQueueDequeueOutputs.actual_outputs _ _ _ _ _ _ _ _ before after.
 have Other:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (1876%num) (Fuint 1) [::other_flush] Dequeue ltac:(cbn [DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
 have Same : other_flush=flush.
 { have Equal:=proj2 Other. rewrite Flush in Equal. inversion Equal. reflexivity. }
 subst other_flush. exists v0,v1,r0,r1,flush. exact (conj Input (conj Enqueue (conj Head (conj Dequeue Tail)))).
Qed.
Theorem actual_step choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store after in
 let head:=to_nat (Store.acc (314%num) store) in
 let tail:=to_nat (Store.acc (312%num) store) in
 let reset:=~~is_zero (Store.acc (2%num) store) in
 exists v0 v1 r0 r1 flush,
 control_view (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store head tail v0 v1 r0 r1 flush /\
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.valid_step head tail (QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.enqueue head tail v0 v1) (QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue head tail r0 r1)=true /\
 Store.acc (314%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 from_nat 2 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next reset flush head (QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.enqueue head tail v0 v1)) /\
 Store.acc (312%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 from_nat 2 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next reset flush tail (QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue head tail r0 r1)).
Proof.
 cbn zeta.
 have [HeadBound HeadEncoding]:=DUTQueueHeadIndex.DUTQueueHeadIndex.actual_head_index _ _ _ _ _ _ _ _ before after.
 have [TailBound TailEncoding]:=DUTQueuePacketIndex.DUTQueuePacketIndex.actual_tail_index _ _ _ _ _ _ _ _ before after.
 have [v0 [v1 [r0 [r1 [flush Controls]]]]]:=actual_control _ _ _ _ _ _ _ _ before after.
 have [Input [Enqueue [Head [Dequeue Tail]]]]:=Controls.
 set head:=to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)).
 set tail:=to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)).
 have HeadNode:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (313%num) (Fuint 2)
 (from_nat 2 (if flush then 0 else Nat.modulo (head+QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.enqueue head tail v0 v1) 4)) Head
 ltac:(cbn [DUTQueueHeadControl.DUTQueueHeadControl.targets QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.enqueue DUTQueueHeadControl.DUTQueueHeadControl.amount List.In];tauto).
 have TailNode:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (311%num) (Fuint 2)
 (from_nat 2 (if flush then 0 else Nat.modulo (tail+QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue head tail r0 r1) 4)) Tail
 ltac:(cbn [DUTQueueDequeueControl.DUTQueueDequeueControl.targets QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue QueueRingControlAlgebra.QueueRingControlAlgebra.dequeue List.In];tauto).
 have NextHead:=DUTQueuePointerRegisters.DUTQueuePointerRegisters.next_head after (proj1 HeadNode).
 have NextTail:=DUTQueuePointerRegisters.DUTQueuePointerRegisters.next_tail after (proj1 TailNode).
 rewrite (proj2 HeadNode) fit_word pointer_word in NextHead.
 rewrite (proj2 TailNode) fit_word pointer_word in NextTail.
 exists v0,v1,r0,r1,flush. split; first exact Controls. split.
 - exact (QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.control_valid head tail v0 v1 r0 r1 HeadBound TailBound).
 - split; [exact NextHead|exact NextTail].
Qed.
Print Assumptions actual_control.
Print Assumptions actual_step.
End DUTQueuePointerStep.
