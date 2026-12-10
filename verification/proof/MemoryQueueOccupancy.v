From Coq Require Import Bool ZArith Lia.
(* Algebra for the actual depth-two FIFO control equations. The adapter
   from actual edge-view signal values to these booleans remains separate. *)
Module MemoryQueueOccupancy.
Definition empty (enq deq full:bool) := Bool.eqb enq deq && negb full.
Definition full (enq deq maybe_full:bool) := Bool.eqb enq deq && maybe_full.
Definition count (enq deq maybe_full:bool) : Z :=
 if Bool.eqb enq deq then if maybe_full then 2 else 0 else 1.
Definition next_maybe_full (maybe_full enq_fire deq_fire:bool) :=
 if xorb enq_fire deq_fire then enq_fire else maybe_full.
Definition bit_count (b:bool) : Z := if b then 1 else 0.
Theorem count_bounds enq deq maybe_full :
 (0 <= count enq deq maybe_full <= 2)%Z.
Proof. destruct enq,deq,maybe_full; cbv [count Bool.eqb]; lia. Qed.
Theorem count_step enq deq maybe_full enq_fire deq_fire :
 (enq_fire = true -> full enq deq maybe_full = false) ->
 (deq_fire = true -> empty enq deq maybe_full = false) ->
 count (xorb enq enq_fire) (xorb deq deq_fire)
   (next_maybe_full maybe_full enq_fire deq_fire) =
 (count enq deq maybe_full + bit_count enq_fire - bit_count deq_fire)%Z.
Proof.
 destruct enq,deq,maybe_full,enq_fire,deq_fire;
 cbv [full empty count next_maybe_full bit_count Bool.eqb andb negb xorb]; intros A B; try (exfalso; specialize (A eq_refl); discriminate);
 try (exfalso; specialize (B eq_refl); discriminate); reflexivity.
Qed.
Theorem dequeue_has_head enq deq maybe_full :
 empty enq deq maybe_full = false -> (0 < count enq deq maybe_full)%Z.
Proof. destruct enq,deq,maybe_full; cbv [empty count Bool.eqb andb negb]; intros; try discriminate; lia. Qed.
Theorem enqueue_has_space enq deq maybe_full :
 full enq deq maybe_full = false -> (count enq deq maybe_full < 2)%Z.
Proof. destruct enq,deq,maybe_full; cbv [full count Bool.eqb andb]; intros; try discriminate; lia. Qed.
Print Assumptions count_step.
Print Assumptions dequeue_has_head.
End MemoryQueueOccupancy.
