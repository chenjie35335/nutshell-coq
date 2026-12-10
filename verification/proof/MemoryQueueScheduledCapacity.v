From Coq Require Import Arith Bool Lia Wf_nat.
From mathcomp Require Import ssreflect.
Module MemoryQueueScheduledCapacity.
Definition advance (normal enqueue ready:bool)(count:nat):nat:=
 if normal then if enqueue then S(if ready then Nat.pred count else count)
 else if ready then Nat.pred count else count else 0.
Fixpoint count_at(normal enqueue ready:nat->bool)(k:nat):nat:=
 match k with 0=>0 | S n=>advance(normal n)(enqueue n)(ready n)(count_at normal enqueue ready n)end.
Fixpoint last_enqueue(enqueue:nat->bool)(k:nat):option nat:=
 match k with 0=>None |S n=>if enqueue n then Some n else last_enqueue enqueue n end.
Definition drain_at(normal ready:nat->bool)k:=orb(negb(normal k))(ready k).
Lemma last_some enqueue:forall k t,last_enqueue enqueue k=Some t ->
 t<k /\enqueue t=true /\forall j,t<j ->j<k ->enqueue j=false.
Proof.
 induction k as[|k IH];intros t At;first discriminate At.
 cbn in At. destruct(enqueue k)eqn:E.
 - injection At as Same. subst t. split;[lia|]. split;[exact E|]. intros j L U. lia.
 - destruct(IH t At)as[L[Hit Last]]. split;[lia|]. split;[exact Hit|].
   intros j Lower Upper. destruct(Nat.eq_dec j k)as[Same|Different].
   + subst j. exact E.
   + apply Last;lia.
Qed.
Lemma last_none enqueue:forall k,last_enqueue enqueue k=None ->forall j,j<k ->enqueue j=false.
Proof.
 induction k as[|k IH];intros At j Bound;first lia.
 cbn in At. destruct(enqueue k)eqn:E;first discriminate At.
 destruct(Nat.eq_dec j k)as[Same|Different].
 - subst j. exact E.
 - apply(IH At). lia.
Qed.
Lemma no_enqueue_step normal ready n:advance normal false ready n<=n.
Proof. destruct normal,ready;cbn;lia. Qed.
Lemma enqueue_empty_step normal ready:advance normal true ready 0<=1.
Proof. destruct normal,ready;cbn;lia. Qed.
Lemma quiet_interval normal enqueue ready start len:
 (forall j,start<=j ->j<start+len ->enqueue j=false) ->
 count_at normal enqueue ready(start+len)<=count_at normal enqueue ready start.
Proof.
 induction len as[|len IH];intro Quiet.
 - rewrite Nat.add_0_r. lia.
 - rewrite Nat.add_succ_r.
   change(advance(normal(start+len))(enqueue(start+len))(ready(start+len))(count_at normal enqueue ready(start+len))<=count_at normal enqueue ready start).
   assert(E:enqueue(start+len)=false)by(apply Quiet;lia). rewrite E.
   eapply Nat.le_trans;[apply no_enqueue_step|]. apply IH. intros j L U. apply Quiet;lia.
Qed.
Lemma quiet_three_drains normal enqueue ready t:
 enqueue(t+1)=false ->enqueue(t+2)=false ->enqueue(t+3)=false ->
 count_at normal enqueue ready(t+1)<=1 ->
 orb(orb(drain_at normal ready(t+1))(drain_at normal ready(t+2)))(drain_at normal ready(t+3))=true ->
 count_at normal enqueue ready(t+4)=0.
Proof.
 intros E1 E2 E3 Bound Deadline.
 assert(F1:count_at normal enqueue ready(t+2)=advance(normal(t+1))(enqueue(t+1))(ready(t+1))(count_at normal enqueue ready(t+1))).
 { replace(t+2)with(S(t+1))by lia. reflexivity. }
 assert(F2:count_at normal enqueue ready(t+3)=advance(normal(t+2))(enqueue(t+2))(ready(t+2))(count_at normal enqueue ready(t+2))).
 { replace(t+3)with(S(t+2))by lia. reflexivity. }
 assert(F3:count_at normal enqueue ready(t+4)=advance(normal(t+3))(enqueue(t+3))(ready(t+3))(count_at normal enqueue ready(t+3))).
 { replace(t+4)with(S(t+3))by lia. reflexivity. }
 rewrite F3 F2 F1 E1 E2 E3.
 assert(Small:count_at normal enqueue ready(t+1)=0 \/count_at normal enqueue ready(t+1)=1)by lia.
 unfold drain_at in Deadline.
 destruct Small as[Zero|One];[rewrite Zero|rewrite One];
 destruct(normal(t+1)),(normal(t+2)),(normal(t+3)),(ready(t+1)),(ready(t+2)),(ready(t+3));cbn in *;congruence.
Qed.
(* These scheduling hypotheses are logical obligations for an actual-event
   instantiation, not additional assumptions of the generated model. *)
Theorem scheduled_capacity normal enqueue ready:
 (forall t j,enqueue t=true ->t<j ->j<=t+3 ->enqueue j=false) ->
 (forall t,enqueue t=true ->orb(orb(drain_at normal ready(t+1))(drain_at normal ready(t+2)))(drain_at normal ready(t+3))=true) ->
 forall k,(enqueue k=true ->count_at normal enqueue ready k=0) /\count_at normal enqueue ready k<=1.
Proof.
 intros Cooldown Deadline.
 apply(well_founded_induction lt_wf). intros k IH.
 assert(Empty:enqueue k=true ->count_at normal enqueue ready k=0).
 { intro Now. destruct(last_enqueue enqueue k)as[t|]eqn:Last.
   - destruct(last_some enqueue k t Last)as[Earlier[Hit Quiet]].
     assert(Gap:t+4<=k).
     { destruct(le_dec k(t+3))as[Short|Long];last lia.
       assert(Bad:enqueue k=false)by(apply(Cooldown t k Hit Earlier Short)).
       rewrite Now in Bad. discriminate Bad. }
     destruct(IH t Earlier)as[BeforeEmpty BeforeBound].
     assert(AtT:count_at normal enqueue ready t=0)by(exact(BeforeEmpty Hit)).
     assert(One:count_at normal enqueue ready(t+1)<=1).
     { replace(t+1)with(S t)by lia. cbn[count_at]. rewrite Hit AtT. apply enqueue_empty_step. }
     assert(Cleared:count_at normal enqueue ready(t+4)=0).
     { apply quiet_three_drains;try exact One;try(apply Deadline;exact Hit);apply(Cooldown t);try exact Hit;lia. }
     pose proof(quiet_interval normal enqueue ready(t+4)(k-(t+4)))as Remaining.
     assert(QuietAfter:forall j,t+4<=j ->j<t+4+(k-(t+4)) ->enqueue j=false).
     { intros j Lower Upper. apply Quiet;lia. }
     specialize(Remaining QuietAfter). replace(t+4+(k-(t+4)))with k in Remaining by lia. rewrite Cleared in Remaining. lia.
   - pose proof(last_none enqueue k Last)as QuietNone.
     pose proof(quiet_interval normal enqueue ready 0 k)as BoundAll.
     assert(NoEnqueue:forall j,0<=j ->j<0+k ->enqueue j=false).
     { intros j L U. apply QuietNone. lia. }
     specialize(BoundAll NoEnqueue). cbn in BoundAll. lia. }
 split;[exact Empty|]. destruct k as[|k];first(cbn;lia).
 destruct(IH k(Nat.lt_succ_diag_r k))as[BeforeEmpty BeforeBound].
 change(advance(normal k)(enqueue k)(ready k)(count_at normal enqueue ready k)<=1).
 destruct(enqueue k)eqn:E.
 - rewrite(BeforeEmpty Logic.eq_refl). apply enqueue_empty_step.
 - eapply Nat.le_trans;[apply no_enqueue_step|exact BeforeBound].
Qed.
Print Assumptions scheduled_capacity.
End MemoryQueueScheduledCapacity.
