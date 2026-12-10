From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Module FetchQueueRingAlgebra.
Definition full (head tail:nat) (maybe:bool) := (head==tail)&&maybe.
Definition empty (head tail:nat) (maybe:bool) := (head==tail)&&~~maybe.
Definition count (head tail:nat) (maybe:bool) := if head==tail then(if maybe then 4 else 0)else Nat.modulo(head+4-tail)4.
Definition active (head tail:nat) (maybe:bool) (position:nat) := Nat.modulo(position+4-tail)4 < count head tail maybe.
Definition enqueue (head tail:nat) (maybe valid:bool) := valid && ~~full head tail maybe.
Definition dequeue (head tail:nat) (maybe ready:bool) := ready && ~~empty head tail maybe.
Definition pointer_next (reset flush:bool) (pointer:nat) (fire:bool) := if reset||flush then 0 else Nat.modulo(pointer+nat_of_bool fire)4.
Definition full_next (reset flush maybe enq deq:bool) := if reset||flush then false else if enq!=deq then enq else maybe.
Definition fresh (head:nat) (enq:bool) (position:nat) := enq&&(position==head).
Lemma cover_certificate :
 all(fun head=>all(fun tail=>all(fun maybe=>all(fun valid=>all(fun ready=>all(fun position=>
 active (pointer_next false false head(enqueue head tail maybe valid))
 (pointer_next false false tail(dequeue head tail maybe ready))
 (full_next false false maybe(enqueue head tail maybe valid)(dequeue head tail maybe ready))position ==>
 (fresh head(enqueue head tail maybe valid)position||active head tail maybe position))
 (iota 0 4))[::false;true])[::false;true])[::false;true])(iota 0 4))(iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_member {A} (predicate:A->bool) xs x : all predicate xs=true ->List.In x xs ->predicate x=true.
Proof. induction xs as[|a xs IH];cbn;first contradiction.
 move/andP=>[Head Tail][Equal|Member];[subst x;exact Head|exact(IH Tail Member)].
Qed.
Lemma four n : n<4 ->List.In n(iota 0 4).
Proof. destruct n as[|[|[|[|n]]]];intro Bound;cbn;try tauto. change(n<0=true)in Bound. by rewrite ltn0 in Bound. Qed.
Lemma boolean b : List.In b[::false;true]. Proof. destruct b;cbn;tauto. Qed.
Theorem step_cover head tail maybe valid ready reset flush position :
 head<4 ->tail<4 ->position<4 ->
 active(pointer_next reset flush head(enqueue head tail maybe valid))
 (pointer_next reset flush tail(dequeue head tail maybe ready))
 (full_next reset flush maybe(enqueue head tail maybe valid)(dequeue head tail maybe ready))position=true ->
 fresh head(enqueue head tail maybe valid)position||active head tail maybe position=true.
Proof. intros Head Tail Position After.
 destruct reset,flush;try (cbn[pointer_next full_next active count]in After;try rewrite ltn0 in After;discriminate).
 have H:=all_member _ _ _ cover_certificate(four head Head).
 have T:=all_member _ _ _ H(four tail Tail).
 have M:=all_member _ _ _ T(boolean maybe).
 have V:=all_member _ _ _ M(boolean valid).
 have R:=all_member _ _ _ V(boolean ready).
 have P:=all_member _ _ _ R(four position Position).
 move/implyP:P=>P. exact(P After).
Qed.
Theorem active_tail head tail maybe : head<4 ->tail<4 ->empty head tail maybe=false ->active head tail maybe tail=true.
Proof. intros Head Tail NotEmpty.
 destruct head as[|[|[|[|head]]]];try (change(head<0=true)in Head;rewrite ltn0 in Head;discriminate).
 all: destruct tail as[|[|[|[|tail]]]];try (change(tail<0=true)in Tail;rewrite ltn0 in Tail;discriminate).
 all: destruct maybe;vm_compute in NotEmpty|-*;try discriminate;reflexivity.
Qed.
Print Assumptions step_cover.
Print Assumptions active_tail.
End FetchQueueRingAlgebra.
