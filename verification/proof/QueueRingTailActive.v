From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutProof Require Import QueueRingWrittenAlgebra.
Module QueueRingTailActive.
Lemma certificate : all (fun head=>all (fun tail=>
 (head != tail) ==> QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.active head tail tail)
 (iota 0 4)) (iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem distinct_tail_active head tail : head < 4 -> tail < 4 -> head != tail ->
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.active head tail tail=true.
Proof.
 move=> Head Tail Distinct.
 have H:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ certificate
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four head Head).
 have /implyP T:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ H
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four tail Tail).
 exact (T Distinct).
Qed.
Print Assumptions distinct_tail_active.
End QueueRingTailActive.
