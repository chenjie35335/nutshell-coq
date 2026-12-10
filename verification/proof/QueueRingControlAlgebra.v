From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutProof Require Import QueueRingWrittenAlgebra.
Module QueueRingControlAlgebra.
Definition ready head tail valid :=
 ((Nat.modulo (head+1) 4 != tail) && (Nat.modulo (head+2) 4 != tail)) || ~~valid.
Definition enqueue head tail valid0 valid1 :=
 if (ready head tail valid0 && valid0) || (ready head tail valid1 && valid1)
 then (if valid0 then 1 else 0)+(if valid1 then 1 else 0) else 0.
Definition dequeue head tail ready0 ready1 :=
 (if ready0 && (head != tail) then 1 else 0)+
 (if ready1 && (head != Nat.modulo (tail+1) 4) && (head != tail) then 1 else 0).
Definition check head tail :=
 all (fun v0=>all (fun v1=>all (fun r0=>all (fun r1=>
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.valid_step head tail
 (enqueue head tail v0 v1) (dequeue head tail r0 r1)) [::false;true]) [::false;true]) [::false;true]) [::false;true].
Lemma control_certificate : all (fun h=>all (check h) (iota 0 4)) (iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bool_member b : List.In b [::false;true].
Proof. destruct b; cbn; auto. Qed.
Theorem control_valid head tail valid0 valid1 ready0 ready1 :
 head < 4 -> tail < 4 ->
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.valid_step head tail
 (enqueue head tail valid0 valid1) (dequeue head tail ready0 ready1)=true.
Proof.
 move=> Head Tail.
 have H:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ control_certificate
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four head Head).
 have T:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ H
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four tail Tail).
 unfold check in T.
 have V0:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ T (bool_member valid0).
 have V1:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ V0 (bool_member valid1).
 have R0:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ V1 (bool_member ready0).
 exact (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ R0 (bool_member ready1)).
Qed.
Print Assumptions control_valid.
End QueueRingControlAlgebra.
