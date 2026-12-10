From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueuePointerCanonicalStep DUTQueueOriginWrittenFlag DUTQueuePointerCarry.
Module DUTQueueOriginWrittenHistory.
Definition invariant store origins := forall position, position < 4 ->
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.active (to_nat (Store.acc (314%num) store)) (to_nat (Store.acc (312%num) store)) position=true ->
 DUTQueueOriginWrittenFlag.DUTQueueOriginWrittenFlag.written (origins position)=true.
Definition state_invariant states origins := exists state,
 LoCircuit.LoCircuit.state_at [::] states=Some state /\
 DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts (LoCircuit.LoCircuit.current_values state) /\ invariant (LoCircuit.LoCircuit.current_values state) origins.
Lemma pointer_bound reset flush pointer delta : QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next reset flush pointer delta < 4.
Proof. destruct reset,flush; cbn [QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next]; try reflexivity. apply/ltP. apply Nat.mod_upper_bound. discriminate. Qed.
Theorem history_written choices k states origins :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins -> state_invariant states origins.
Proof.
 move=> History.
 induction History as [initial_inputs initial k inputs states view Initialize Run |
 k older i0 s0 i1 s1 origins v0 v1 History IH Run].
 - exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view). split.
   + exact (DUTQueuePointerFacts.DUTQueuePointerFacts.first _ _ _ _ _ _ view Initialize).
   + intros position Position Active.
     have H:=DUTQueueHeadInitial.DUTQueueHeadInitial.first_head_zero _ _ _ _ _ _ view Initialize.
     have T:=DUTQueuePacketInitial.DUTQueuePacketInitial.first_tail_zero _ _ _ _ _ _ view Initialize.
     unfold QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.active,QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.count in Active. rewrite H T in Active. discriminate.
 - destruct IH as [state [Root [Pointers Before]]].
   have Equal : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v0.
   { rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) in Root. inversion Root. reflexivity. }
   subst state.
   change (DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts (ActualRegisterLane.ActualRegisterLane.lane_store v0)) in Pointers.
   change (invariant (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins) in Before.
   have [HeadBound HeadEncoding]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Pointers.
   have [TailBound TailEncoding]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ Pointers.
   have [b0 [b1 [r0 [r1 [flush [Controls [Valid [NextHead NextTail]]]]]]]]:=DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.actual_step _ _ _ _ _ v0 Pointers.
   have [CarryHead CarryTail]:=DUTQueuePointerCarry.DUTQueuePointerCarry.actual_carry _ _ _ _ _ _ _ _ v0 v1.
   rewrite NextHead in CarryHead. rewrite NextTail in CarryTail.
   set head:=to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0)).
   set tail:=to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0)).
   set reset:=~~is_zero (Store.acc (2%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0)).
   set enqueue:=QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.enqueue head tail b0 b1.
   set dequeue:=QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue head tail r0 r1.
   have HeadAfter : to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store v1))=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next reset flush head enqueue.
   { rewrite CarryHead. apply (@to_nat_from_nat_bounded 2). exact (pointer_bound reset flush head enqueue). }
   have TailAfter : to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store v1))=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.pointer_next reset flush tail dequeue.
   { rewrite CarryTail. apply (@to_nat_from_nat_bounded 2). exact (pointer_bound reset flush tail dequeue). }
   exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root v1). split.
   + exact (DUTQueuePointerFacts.DUTQueuePointerFacts.adjacent _ _ _ _ _ _ _ _ v0 v1).
   + intros position Position Active.
     change (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.active (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store v1)))
     (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store v1))) position=true) in Active.
     rewrite HeadAfter TailAfter in Active.
     have Preserved:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.preserves_written head tail enqueue dequeue reset flush
     (fun p=>DUTQueueOriginWrittenFlag.DUTQueueOriginWrittenFlag.written (origins p)) HeadBound TailBound Valid Before position Position Active.
     rewrite (DUTQueueOriginWrittenFlag.DUTQueueOriginWrittenFlag.control_advance k (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0) (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins head tail b0 b1 r0 r1 flush
     position HeadBound Position Controls).
     exact Preserved.
Qed.
Print Assumptions history_written.
End DUTQueueOriginWrittenHistory.
