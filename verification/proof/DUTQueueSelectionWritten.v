From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueuePointerStep QueuePacketSelectionWritten.
Module DUTQueueSelectionWritten.
Theorem control_selection te store head tail v0 v1 r0 r1 flush old position :
 head < 4 -> position < 4 ->
 DUTQueuePointerStep.DUTQueuePointerStep.control_view te store head tail v0 v1 r0 r1 flush ->
 QueuePacketSelectionWritten.QueuePacketSelectionWritten.flag old (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position te store)=
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.written_next (~~is_zero (Store.acc (2%num) store)) head
 (QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.enqueue head tail v0 v1) (fun _=>old) position.
Proof.
 move=> Head Position [Input [Enqueue [HeadOutputs [Dequeue Tail]]]].
 have Index0:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (3223%num) (Fuint 2) (from_nat 2 head) HeadOutputs
 ltac:(cbn [DUTQueueHeadControl.DUTQueueHeadControl.targets List.In];tauto).
 have Index1:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (2890%num) (Fuint 2) (from_nat 2 (Nat.modulo (head+1) 4)) HeadOutputs
 ltac:(cbn [DUTQueueHeadControl.DUTQueueHeadControl.targets List.In];tauto).
 have Wen:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (2225%num) (Fuint 1) [::QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail && (v0 || v1)] Enqueue
 ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Enqueue0:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (3002%num) (Fuint 1) [::0 < QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.amount v0 v1] Enqueue
 ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets DUTQueueEnqueueControl.DUTQueueEnqueueControl.amount QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.amount List.In];tauto).
 have Enqueue1:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (2450%num) (Fuint 1) [::1 < QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.amount v0 v1] Enqueue
 ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets DUTQueueEnqueueControl.DUTQueueEnqueueControl.amount QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.amount List.In];tauto).
 exact (QueuePacketSelectionWritten.QueuePacketSelectionWritten.selection_flag te store head position v0 v1 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail && (v0 || v1))
 (~~is_zero (Store.acc (2%num) store)) old Head Position (proj1 Index0) (proj1 Index1)
 (proj2 Index0) (proj2 Index1) ltac:(by rewrite negbK) (proj2 Wen) (proj2 Enqueue0) (proj2 Enqueue1)).
Qed.
Print Assumptions control_selection.
End DUTQueueSelectionWritten.
