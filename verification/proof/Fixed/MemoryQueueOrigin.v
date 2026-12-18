From Coq Require Import List Bool.
Import ListNotations.
Module MemoryQueueOrigin.
(* Events are stored newest first; no event or fairness restriction is
   assumed. A reset discards occupancy, including simultaneous requests. *)
Record event := Event { reset : bool; push : bool; pop : bool }.
Definition next (old:bool) (e:event) : bool :=
 if reset e then false else
 if Bool.eqb (push e) (pop e) then old else push e.
Definition idle e := reset e = false /\ push e = false /\ pop e = false.
Inductive execution : list event -> bool -> Prop :=
| initial : execution [] false
| tick events old e : execution events old -> execution (e::events) (next old e).
Theorem occupied_origin events : execution events true ->
 exists newer captured older,
 events = newer ++ captured :: older /\
 Forall idle newer /\ reset captured = false /\ push captured = true.
Proof.
 intros Run. remember true as full eqn:Full in Run.
 induction Run as [|events old e Run IH].
 - discriminate.
 - destruct e as [r p q]; destruct r, p, q, old;
   simpl in Full; try discriminate;
   try solve [exists [], (Event false true true), events;
      simpl; repeat split; constructor];
   try solve [exists [], (Event false true false), events;
      simpl; repeat split; constructor].
   destruct (IH eq_refl) as [newer [captured [older [Eq [Idle [Reset Push]]]]]].
   exists (Event false false false :: newer), captured, older.
   simpl. split; [now rewrite Eq|]. split; [constructor|]; auto.
   unfold idle; simpl; auto.
Qed.
Print Assumptions occupied_origin.
End MemoryQueueOrigin.
