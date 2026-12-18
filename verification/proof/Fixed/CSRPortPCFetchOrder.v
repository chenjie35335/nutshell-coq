From Coq Require Import List Arith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutFixed Require Import FetchQueueRingAlgebra.
Module CSRPortPCFetchOrder.
Import FetchQueueRingAlgebra.FetchQueueRingAlgebra.
Section Values.
Variable A:Type.
Definition update (before:nat->A) (head:nat) (enq:bool) capture :=
 fun i=>if enq && (i==head) then capture else before i.
Definition positions head tail maybe:=map(fun offset=>Nat.modulo(tail+offset)4)(iota 0(count head tail maybe)).
Definition ordered head tail maybe(source:nat->A):=map source(positions head tail maybe).

Lemma fifo_step head tail maybe valid ready reset flush source capture:
 head<4 ->tail<4 ->
 let enq:=enqueue head tail maybe valid in
 let deq:=dequeue head tail maybe ready in
 ordered(pointer_next reset flush head enq)(pointer_next reset flush tail deq)
 (full_next reset flush maybe enq deq)(update source head enq capture)=
 if reset||flush then[::]else
 (if deq then behead(ordered head tail maybe source)else ordered head tail maybe source)++
 (if enq then[::capture]else[::]).
Proof.
 move=>Head Tail.
 destruct head as[|[|[|[|head]]]];try discriminate Head;
 destruct tail as[|[|[|[|tail]]]];try discriminate Tail;
 destruct maybe,valid,ready,reset,flush;reflexivity.
Qed.

Lemma bounded h t m i: List.In i (positions h t m) -> i<4.
Proof.
 unfold positions. change (List.In i (List.map (fun offset=>Nat.modulo (t+offset) 4) (iota 0 (count h t m))) -> i<4).
 move/List.in_map_iff=> [k [<- _]]. apply/ltP. apply Nat.mod_upper_bound. discriminate.
Qed.
Lemma replace h t m (old new:nat->A):
 (forall i,i<4 ->old i=new i) ->ordered h t m old=ordered h t m new.
Proof.
 move=> E. unfold ordered. apply List.map_ext_in. move=> i Hin. exact (E i (bounded _ _ _ _ Hin)).
Qed.
Lemma transition h t m valid ready reset flush (old new:nat->A) capture:
 h<4 ->t<4 ->
 let enq:=enqueue h t m valid in let deq:=dequeue h t m ready in
 (reset=false ->flush=false ->forall i,i<4 ->new i=update old h enq capture i) ->
 ordered (pointer_next reset flush h enq) (pointer_next reset flush t deq)
   (full_next reset flush m enq deq) new =
 if reset || flush then [::] else
 (if deq then behead (ordered h t m old) else ordered h t m old) ++ (if enq then [::capture] else [::]).
Proof.
 move=> H T enq deq E. destruct reset,flush;try reflexivity.
 rewrite (replace _ _ _ _ _ (E Logic.eq_refl Logic.eq_refl)).
 exact (fifo_step _ _ _ _ _ false false _ _ H T).
Qed.
Lemma first h t m (old:nat->A):
 h<4 ->t<4 -> empty h t m=false ->
 ordered h t m old=old t::behead (ordered h t m old).
Proof.
 move=> H T. destruct h as [|[|[|[|h]]]];try discriminate H;
 destruct t as [|[|[|[|t]]]];try discriminate T;
 destruct m;intro V;first [reflexivity|discriminate V].
Qed.
End Values.
Print Assumptions transition.
End CSRPortPCFetchOrder.
