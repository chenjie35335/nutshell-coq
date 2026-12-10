From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueuePointerStep QueuePacketWriteSemantics.
Module QueueControlNoSecondInput.
Lemma singleton_zero b : is_zero [::b]=~~b.
Proof. destruct b; reflexivity. Qed.
Theorem control_select_never_input1 te store head tail v0 v1 r0 r1 flush :
 DUTQueuePointerStep.DUTQueuePointerStep.control_view te store head tail v0 v1 r0 r1 flush ->
 is_zero (Store.acc (2221%num) store)=true ->
 forall position,QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position te store <> QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input1.
Proof.
 move=> [Input [Output [Head [Dequeue Tail]]]] Zero.
 have V1:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (2221%num) (Fuint 1) [::v1] Input ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 rewrite (proj2 V1) in Zero. destruct v1; first discriminate Zero.
 have Wen:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (2225%num) (Fuint 1) [::QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail && (v0 || false)] Output ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Arb:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (3334%num) (Fuint 1) [::v0] Output ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Enqueue0:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (3002%num) (Fuint 1) [::0 < DUTQueueEnqueueControl.DUTQueueEnqueueControl.amount v0 false] Output ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Enqueue1:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ (2450%num) (Fuint 1) [::1 < DUTQueueEnqueueControl.DUTQueueEnqueueControl.amount v0 false] Output ltac:(cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 move=> position. unfold QueuePacketWriteSemantics.QueuePacketWriteSemantics.select. rewrite (proj2 Wen) (proj2 Arb) (proj2 Enqueue0) (proj2 Enqueue1) !singleton_zero.
 destruct v0; destruct (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail); cbn [DUTQueueEnqueueControl.DUTQueueEnqueueControl.amount].
 all: repeat match goal with |-context[is_zero ?word]=>destruct (is_zero word) end; cbn; discriminate.
Qed.
Print Assumptions control_select_never_input1.
End QueueControlNoSecondInput.
