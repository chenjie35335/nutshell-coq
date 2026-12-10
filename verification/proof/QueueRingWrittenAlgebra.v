From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Module QueueRingWrittenAlgebra.
Definition count head tail := Nat.modulo (head+4-tail) 4.
Definition active head tail position := Nat.modulo (position+4-tail) 4 < count head tail.
Definition allow head tail := count head tail < 2.
Definition fresh head enqueue position :=
 ((0 < enqueue) && (position == head)) ||
 ((1 < enqueue) && (position == Nat.modulo (head+1) 4)).
Definition valid_step head tail enqueue dequeue :=
 (enqueue < 3) && (dequeue < 3) && (dequeue <= count head tail) &&
 ((enqueue == 0) || allow head tail).
Lemma cover_certificate :
 all (fun head=>all (fun tail=>all (fun enqueue=>all (fun dequeue=>all (fun position=>
 (valid_step head tail enqueue dequeue &&
  active (Nat.modulo (head+enqueue) 4) (Nat.modulo (tail+dequeue) 4) position) ==>
 (fresh head enqueue position || active head tail position))
 (iota 0 4)) (iota 0 3)) (iota 0 3)) (iota 0 4)) (iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_member {A} (f:A->bool) xs x : all f xs=true -> List.In x xs -> f x=true.
Proof.
 induction xs as [|a xs IH]; cbn; first contradiction.
 move/andP=>[Head Tail] [Equal|Member]; [subst x;exact Head|exact (IH Tail Member)].
Qed.
Lemma in_four n : n < 4 -> List.In n (iota 0 4).
Proof.
 destruct n as [|[|[|[|n]]]]; intro Bound.
 - left. reflexivity.
 - right. left. reflexivity.
 - right. right. left. reflexivity.
 - right. right. right. left. reflexivity.
 - change ((n < 0)=true) in Bound. by rewrite ltn0 in Bound.
Qed.
Lemma in_three n : n < 3 -> List.In n (iota 0 3).
Proof.
 destruct n as [|[|[|n]]]; intro Bound.
 - left. reflexivity.
 - right. left. reflexivity.
 - right. right. left. reflexivity.
 - change ((n < 0)=true) in Bound. by rewrite ltn0 in Bound.
Qed.
Theorem step_cover head tail enqueue dequeue position :
 head < 4 -> tail < 4 -> position < 4 ->
 valid_step head tail enqueue dequeue=true ->
 active (Nat.modulo (head+enqueue) 4) (Nat.modulo (tail+dequeue) 4) position=true ->
 fresh head enqueue position || active head tail position=true.
Proof.
 move=> Head Tail Position Valid After.
 have /andP[/andP[/andP[Enqueue Dequeue] _] _]:=Valid.
 have H:=all_member _ _ _ cover_certificate (in_four head Head).
 have T:=all_member _ _ _ H (in_four tail Tail).
 have E:=all_member _ _ _ T (in_three enqueue Enqueue).
 have D:=all_member _ _ _ E (in_three dequeue Dequeue).
 have Check:=all_member _ _ _ D (in_four position Position).
 move/implyP:Check=>Check. apply Check. by rewrite Valid After.
Qed.
Definition written_next reset head enqueue (written:nat->bool) position :=
 if reset then false else fresh head enqueue position || written position.
Definition pointer_next reset flush pointer delta :=
 if reset || flush then 0 else Nat.modulo (pointer+delta) 4.
Theorem preserves_written head tail enqueue dequeue reset flush written :
 head < 4 -> tail < 4 -> valid_step head tail enqueue dequeue=true ->
 (forall position, position < 4 -> active head tail position=true -> written position=true) ->
 forall position, position < 4 ->
 active (pointer_next reset flush head enqueue) (pointer_next reset flush tail dequeue) position=true ->
 written_next reset head enqueue written position=true.
Proof.
 move=> Head Tail Valid Before position Position.
 unfold pointer_next,written_next.
 destruct reset,flush; cbn; try (unfold active,count; cbn; discriminate).
 move=> After.
 have Cover:=step_cover head tail enqueue dequeue position Head Tail Position Valid After.
 move/orP:Cover=>[Fresh|Old].
 - by rewrite Fresh.
 - by rewrite (Before position Position Old) orbT.
Qed.
Print Assumptions step_cover.
Print Assumptions preserves_written.
End QueueRingWrittenAlgebra.
