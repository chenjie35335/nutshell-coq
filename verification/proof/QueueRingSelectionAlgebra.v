From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutProof Require Import QueueRingWrittenAlgebra QueueRingControlAlgebra.
Module QueueRingSelectionAlgebra.
Definition amount (v0 v1:bool) := (if v0 then 1 else 0)+(if v1 then 1 else 0).
Definition selected_written reset head v0 v1 wen old position :=
 if reset then false else if wen then
 if ((1 < amount v0 v1) && (position == Nat.modulo (head+1) 4)) ||
 ((0 < amount v0 v1) && (position == head)) then true else old
 else old.
Definition check head position :=
 all (fun v0=>all (fun v1=>all (fun wen=>all (fun reset=>all (fun old=>
 selected_written reset head v0 v1 wen old position ==
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.written_next reset head
 (if wen then amount v0 v1 else 0) (fun _=>old) position)
 [::false;true]) [::false;true]) [::false;true]) [::false;true]) [::false;true].
Lemma certificate : all (fun head=>all (check head) (iota 0 4)) (iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem selection_written reset head v0 v1 wen old position :
 head < 4 -> position < 4 ->
 selected_written reset head v0 v1 wen old position =
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.written_next reset head
 (if wen then amount v0 v1 else 0) (fun _=>old) position.
Proof.
 move=> Head Position.
 have H:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ certificate
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four head Head).
 have P:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ H
 (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four position Position).
 unfold check in P.
 have V0:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ P
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member v0).
 have V1:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ V0
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member v1).
 have W:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ V1
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member wen).
 have R:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ W
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member reset).
 have /eqP Result:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ R
 (QueueRingControlAlgebra.QueueRingControlAlgebra.bool_member old).
 exact Result.
Qed.
Print Assumptions selection_written.
End QueueRingSelectionAlgebra.
