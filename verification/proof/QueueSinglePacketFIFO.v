From Coq Require Import List Lia Arith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutProof Require QueueRingWrittenAlgebra.
Module QueueSinglePacketFIFO.

Definition contents{A:Type}head tail(origins:nat->A):seq A:=
 map(fun i=>origins(Nat.modulo(tail+i)4))(iota 0(NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.count head tail)).
Definition update{A:Type}(zero:A)reset head enqueue(item:A)(origins:nat->A)position:=
 if reset then zero else if enqueue&&(position==head)then item else origins position.
Lemma contents_ext{A:Type}head tail(f g:nat->A):
 (forall position,position<4 ->f position=g position) ->contents head tail f=contents head tail g.
Proof.
 move=>Same. apply eq_in_map. move=>i Member.
 apply Same. apply/ltP. apply Nat.mod_upper_bound. discriminate.
Qed.
(* FIFO equality includes canceled entries physically retained on flush:
   resetting pointers makes them inactive, without claiming their data clears. *)
Theorem step_contents{A:Type}(zero item:A)origins head tail enqueue dequeue reset flush:
 head<4 ->tail<4 ->NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.valid_step head tail(if enqueue then 1 else 0)dequeue=true ->
 contents(NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next reset flush head(if enqueue then 1 else 0))
  (NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next reset flush tail dequeue)(update zero reset head enqueue item origins)=
 if reset||flush then[::]else drop dequeue(contents head tail origins)++(if enqueue then[::item]else[::]).
Proof.
 move/ltP=>Head. move/ltP=>Tail. move=>Valid.
 have /andP[/andP[/andP[_ DBound]_]_]:=Valid.
 have D:=elimT ltP DBound.
 destruct head as[|[|[|[|head]]]];try lia;
 destruct tail as[|[|[|[|tail]]]];try lia;
 destruct dequeue as[|[|[|dequeue]]];try lia;
 destruct enqueue,reset,flush;
 cbn[NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.valid_step NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.count NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next contents update iota drop cat]in Valid|-*;
 try discriminate Valid;reflexivity.
Qed.
Print Assumptions step_contents.
End QueueSinglePacketFIFO.
