From Coq Require Import Bool List.
Import ListNotations.
From NutProof Require Import MemoryQueueOccupancy.
Module MemoryQueueOrder.
Definition contents {A:Type} (enq deq maybe_full:bool) (mem:bool->A) : list A :=
 if MemoryQueueOccupancy.MemoryQueueOccupancy.empty enq deq maybe_full then []
 else if MemoryQueueOccupancy.MemoryQueueOccupancy.full enq deq maybe_full
      then [mem deq;mem (negb deq)] else [mem deq].
Definition written {A:Type} (enq fire:bool) (payload:A) (mem:bool->A) : bool->A :=
 fun addr => if fire && Bool.eqb addr enq then payload else mem addr.
Lemma contents_ext {A:Type} enq deq maybe_full (left right:bool->A) :
 (forall addr, left addr=right addr) -> contents enq deq maybe_full left=contents enq deq maybe_full right.
Proof.
 intros Equal. unfold contents.
 destruct (MemoryQueueOccupancy.MemoryQueueOccupancy.empty enq deq maybe_full); [reflexivity|].
 destruct (MemoryQueueOccupancy.MemoryQueueOccupancy.full enq deq maybe_full); repeat rewrite Equal; reflexivity.
Qed.
Theorem contents_step {A:Type} enq deq maybe_full E D (payload:A) mem :
 (E=true -> MemoryQueueOccupancy.MemoryQueueOccupancy.full enq deq maybe_full=false) ->
 (D=true -> MemoryQueueOccupancy.MemoryQueueOccupancy.empty enq deq maybe_full=false) ->
 contents (xorb enq E) (xorb deq D)
 (MemoryQueueOccupancy.MemoryQueueOccupancy.next_maybe_full maybe_full E D)
 (written enq E payload mem) =
 (if D then tl (contents enq deq maybe_full mem) else contents enq deq maybe_full mem) ++
 (if E then [payload] else []).
Proof.
 destruct enq,deq,maybe_full,E,D;
 cbv [contents written MemoryQueueOccupancy.MemoryQueueOccupancy.empty
 MemoryQueueOccupancy.MemoryQueueOccupancy.full
 MemoryQueueOccupancy.MemoryQueueOccupancy.next_maybe_full Bool.eqb andb negb xorb];
 intros GE GD; try (exfalso; specialize (GE eq_refl); discriminate);
 try (exfalso; specialize (GD eq_refl); discriminate); reflexivity.
Qed.
Lemma reset_empty {A:Type} (mem:bool->A) : contents false false false mem=[].
Proof. reflexivity. Qed.
Lemma nonempty_head {A:Type} enq deq maybe_full (mem:bool->A) :
 MemoryQueueOccupancy.MemoryQueueOccupancy.empty enq deq maybe_full=false ->
 exists tail, contents enq deq maybe_full mem=mem deq::tail.
Proof.
 destruct enq,deq,maybe_full; cbv [contents MemoryQueueOccupancy.MemoryQueueOccupancy.empty
 MemoryQueueOccupancy.MemoryQueueOccupancy.full Bool.eqb andb negb];
 intro Valid; try discriminate; eexists; reflexivity.
Qed.
Print Assumptions contents_step.
Print Assumptions nonempty_head.
End MemoryQueueOrder.
