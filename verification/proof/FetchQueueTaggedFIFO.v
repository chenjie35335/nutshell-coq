From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutProof Require FetchQueueRingAlgebra.
Module FetchQueueTaggedFIFO.

Definition positions head tail maybe:=
 map(fun offset=>Nat.modulo(tail+offset)4)(iota 0(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.count head tail maybe)).
Definition ordered {A:Type} head tail maybe(source:nat->option A):=
 map source(positions head tail maybe).
(* Reset clears physical tags. Flush empties the active FIFO through the
   pointer/full update; unoccupied physical tags may remain stale. *)
Definition update {A:Type}(source:nat->option A)reset head enq(capture:A):nat->option A:=
 fun position=>if reset then None else
 if enq&&(position==head)then Some capture else source position.
(* The payload type and function are arbitrary. Only the sixteen ring
   pointer states and the actual Boolean controls are enumerated. *)
Theorem fifo_step {A:Type} head tail maybe valid ready reset flush
 (source:nat->option A)(capture:A):
 head<4 ->tail<4 ->
 let enq:=NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid in
 let deq:=NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready in
 ordered(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush head enq)(NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.pointer_next reset flush tail deq)
 (NutProof.FetchQueueRingAlgebra.FetchQueueRingAlgebra.full_next reset flush maybe enq deq)(update source reset head enq capture)=
 if reset||flush then[::]else
 (if deq then behead(ordered head tail maybe source)else ordered head tail maybe source)++
 (if enq then[::Some capture]else[::]).
Proof.
 move=>Head Tail.
 destruct head as[|[|[|[|head]]]];try discriminate Head;
 destruct tail as[|[|[|[|tail]]]];try discriminate Tail;
 destruct maybe,valid,ready,reset,flush;reflexivity.
Qed.
Print Assumptions fifo_step.
End FetchQueueTaggedFIFO.
