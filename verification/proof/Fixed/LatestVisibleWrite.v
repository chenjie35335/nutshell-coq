From Coq Require Import List.
Import ListNotations.

(* Histories are ordered newest first.  A None port holds the old value. *)
Section LatestWrite.
Context {Payload Event : Type}.
Variable port : Event -> option Payload.
Variable norm : Payload -> Payload.
Variable reset : Payload.

Fixpoint latest (stores : list Event) : Payload :=
  match stores with
  | [] => reset
  | event :: older =>
      match port event with
      | Some value => norm value
      | None => latest older
      end
  end.

Definition final_writes_equal_reset (stores : list Event) : Prop :=
  forall newer event older value,
    stores = newer ++ event :: older ->
    Forall (fun sample => port sample = None) newer ->
    port event = Some value -> norm value = reset.

Lemma latest_skip newer older :
  Forall (fun sample => port sample = None) newer ->
  latest (newer ++ older) = latest older.
Proof.
  intro Quiet.
  induction Quiet as [|event newer Off Quiet IH].
  - reflexivity.
  - cbn [app latest]. rewrite Off. exact IH.
Qed.

Theorem latest_reset_iff stores :
  latest stores = reset <-> final_writes_equal_reset stores.
Proof.
  split.
  - intros Equal newer event older value Split Quiet Write.
    rewrite Split in Equal.
    rewrite latest_skip in Equal by exact Quiet.
    cbn [latest] in Equal. rewrite Write in Equal. exact Equal.
  - unfold final_writes_equal_reset.
    induction stores as [|event older IH]; intro Matches.
    + reflexivity.
    + cbn [latest]. destruct (port event) as [value|] eqn:Write.
      * apply (Matches [] event older value).
        -- reflexivity.
        -- constructor.
        -- exact Write.
      * apply IH. intros newer sample suffix value Split Quiet Hit.
        apply (Matches (event :: newer) sample suffix value).
        -- cbn [app]. now rewrite Split.
        -- constructor; assumption.
        -- exact Hit.
Qed.

Section Replay.
Context {State : Type}.
Variable state : State -> Payload.
Variable initial : State.
Variable step : Event -> State -> State -> Prop.
Hypothesis initial_value : state initial = reset.
Hypothesis transition : forall event previous current,
  step event previous current ->
  state current =
    match port event with
    | Some value => norm value
    | None => state previous
    end.

Inductive replay : list Event -> State -> Prop :=
| replay_nil : replay [] initial
| replay_step : forall older previous event current,
    replay older previous -> step event previous current ->
    replay (event :: older) current.

Theorem replay_latest stores current :
  replay stores current -> state current = latest stores.
Proof.
  intro History.
  induction History as [|older previous event current History IH Step].
  - exact initial_value.
  - rewrite (transition event previous current Step).
    cbn [latest]. destruct (port event); [reflexivity|exact IH].
Qed.

Theorem replay_reset_iff stores current :
  replay stores current ->
  (state current = reset <-> final_writes_equal_reset stores).
Proof.
  intro History. rewrite (replay_latest stores current History).
  apply latest_reset_iff.
Qed.
End Replay.
End LatestWrite.

Definition latest_write_audit :=
  (@latest_skip, @latest_reset_iff, @replay_latest, @replay_reset_iff).
Print Assumptions latest_write_audit.
