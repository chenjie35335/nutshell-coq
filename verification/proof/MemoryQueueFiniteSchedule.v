From Coq Require Import List Arith Bool Lia.
From mathcomp Require Import ssreflect.
From NutProof Require MemoryQueueScheduledCapacity.
Module MemoryQueueFiniteSchedule.
Record event:=Event{normal:bool;enqueue:bool;ready:bool}.
Definition padding:=Event false false false.
Definition event_at(events:list event)k:=nth k events padding.
Definition normal_at events k:=normal(event_at events k).
Definition enqueue_at events k:=enqueue(event_at events k).
Definition ready_at events k:=ready(event_at events k).
Definition count events k:=MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.count_at(normal_at events)(enqueue_at events)(ready_at events)k.
Lemma nth_prefix (A:Type)(fallback:A):forall xs ys n,n<length xs ->nth n(xs++ys)fallback=nth n xs fallback.
Proof.
 induction xs as[|x xs IH];intros ys n Bound;first(cbn in Bound;lia).
 destruct n as[|n];first reflexivity. cbn in *. apply IH. lia.
Qed.
Lemma nth_boundary (A:Type)(fallback:A):forall xs x,nth(length xs)(xs++x::nil)fallback=x.
Proof. induction xs as[|a xs IH];intro x;cbn;auto. Qed.
Lemma nth_outside (A:Type)(fallback:A):forall xs n,length xs<=n ->nth n xs fallback=fallback.
Proof.
 induction xs as[|a xs IH];intros n Bound;first(destruct n;reflexivity).
 destruct n as[|n];first(cbn in Bound;lia). cbn in *. apply IH. lia.
Qed.
Lemma padding_values events k:length events<=k ->normal_at events k=false /\enqueue_at events k=false /\ready_at events k=false.
Proof.
 intro Outside. unfold normal_at,enqueue_at,ready_at,event_at.
 rewrite(nth_outside _ padding events k Outside). repeat split;reflexivity.
Qed.
Lemma counts_ext n0 e0 r0 n1 e1 r1:forall k,
 (forall j,j<k ->n0 j=n1 j /\e0 j=e1 j /\r0 j=r1 j) ->
 MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.count_at n0 e0 r0 k=MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.count_at n1 e1 r1 k.
Proof.
 induction k as[|k IH];intro Same;first reflexivity.
 cbn[MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.count_at].
 destruct(Same k(Nat.lt_succ_diag_r k))as[N[E R]]. rewrite N E R.
 rewrite IH;first reflexivity. intros j Bound. apply Same. lia.
Qed.
Lemma append_count events e:
 count(events++e::nil)(length(events++e::nil))=
 MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.advance(normal e)(enqueue e)(ready e)(count events(length events)).
Proof.
 unfold count. rewrite app_length. cbn[length]. replace(length events+1)with(S(length events))by lia.
 cbn[MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.count_at].
 assert(N:normal_at(events++e::nil)(length events)=normal e).
 { unfold normal_at,event_at. rewrite nth_boundary. reflexivity. }
 assert(E:enqueue_at(events++e::nil)(length events)=enqueue e).
 { unfold enqueue_at,event_at. rewrite nth_boundary. reflexivity. }
 assert(R:ready_at(events++e::nil)(length events)=ready e).
 { unfold ready_at,event_at. rewrite nth_boundary. reflexivity. }
 rewrite N E R.
 assert(Prefix:MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.count_at(normal_at(events++e::nil))(enqueue_at(events++e::nil))(ready_at(events++e::nil))(length events)=MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.count_at(normal_at events)(enqueue_at events)(ready_at events)(length events)).
 { apply counts_ext. intros j Bound. unfold normal_at,enqueue_at,ready_at,event_at.
   rewrite(nth_prefix _ padding events(e::nil)j Bound). repeat split;reflexivity. }
 rewrite Prefix. reflexivity.
Qed.
(* Only in-prefix scheduling needs a circuit proof. Beyond the finite prefix,
   mathematical reset padding supplies the drain; no future eval is assumed. *)
Theorem finite_scheduled_capacity events:
 (forall t j,t<length events ->j<length events ->enqueue_at events t=true ->t<j ->j<=t+3 ->enqueue_at events j=false) ->
 (forall t,t+3<length events ->enqueue_at events t=true ->orb(orb(MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at(normal_at events)(ready_at events)(t+1))(MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at(normal_at events)(ready_at events)(t+2)))(MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at(normal_at events)(ready_at events)(t+3))=true) ->
 forall k,(enqueue_at events k=true ->count events k=0) /\count events k<=1.
Proof.
 intros Cooldown Deadline. unfold count. apply MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.scheduled_capacity.
 - intros t j Hit Lower Upper.
   destruct(lt_dec t(length events))as[Inside|Outside].
   + destruct(lt_dec j(length events))as[JInside|JOutside].
     * exact(Cooldown t j Inside JInside Hit Lower Upper).
     * exact(proj1(proj2(padding_values events j ltac:(lia)))).
   + pose proof(proj1(proj2(padding_values events t ltac:(lia))))as Zero. rewrite Hit in Zero. discriminate Zero.
 - intros t Hit. destruct(lt_dec(t+3)(length events))as[Inside|Outside].
   + exact(Deadline t Inside Hit).
   + destruct(padding_values events(t+3)ltac:(lia))as[N[E R]].
     unfold MemoryQueueScheduledCapacity.MemoryQueueScheduledCapacity.drain_at. rewrite N R. cbn. apply orb_true_r.
Qed.
Print Assumptions finite_scheduled_capacity.
End MemoryQueueFiniteSchedule.
