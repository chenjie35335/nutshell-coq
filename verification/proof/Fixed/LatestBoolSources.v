From Coq Require Import List.
From NutFixed Require LatestVisibleWrite.
Import ListNotations.

Module LatestBoolSources.
Section Sources.
Context {Event : Type}.
Variable port : Event -> option bool.

Definition quiet (stores : list Event) :=
  Forall (fun event => port event = None) stores.

Definition last_source (stores : list Event) (value : bool) :=
  exists newer event older,
    stores = newer ++ event :: older /\ quiet newer /\ port event = Some value.

Lemma source_cases stores :
  quiet stores \/ exists value, last_source stores value.
Proof.
  induction stores as [|event older IH].
  - left. constructor.
  - destruct (port event) as [value|] eqn:Write.
    + right. exists value. exists [], event, older.
      split; [reflexivity|]. split; [constructor|exact Write].
    + destruct IH as [Quiet|[value [newer [sample [suffix [Split [Quiet Hit]]]]]]].
      * left. constructor; assumption.
      * right. exists value. exists (event :: newer), sample, suffix.
        split; [cbn [app]; now rewrite Split|].
        split; [constructor; assumption|exact Hit].
Qed.

Lemma latest_quiet reset stores :
  quiet stores ->
  LatestVisibleWrite.latest port (fun value => value) reset stores = reset.
Proof.
  unfold quiet. intro Quiet.
  induction Quiet as [|event older Off Quiet IH].
  - reflexivity.
  - cbn [LatestVisibleWrite.latest]. rewrite Off. exact IH.
Qed.

Lemma latest_source reset stores value :
  last_source stores value ->
  LatestVisibleWrite.latest port (fun bit => bit) reset stores = value.
Proof.
  intros [newer [event [older [Split [Quiet Write]]]]].
  rewrite Split.
  rewrite (LatestVisibleWrite.latest_skip port (fun bit => bit) reset
    newer (event :: older) Quiet).
  cbn [LatestVisibleWrite.latest]. rewrite Write. reflexivity.
Qed.
End Sources.

Section Pair.
Context {Left Right : Type}.
Variable left_port : Left -> option bool.
Variable right_port : Right -> option bool.
Variable left_reset right_reset : bool.

(* Some false is an effective clear, whereas None retains the previous bit.
   Only the first effective writer on each side constrains this condition. *)
Definition source_agreement (left : list Left) (right : list Right) :=
  (quiet left_port left -> quiet right_port right -> left_reset = right_reset) /\
  (forall value, last_source left_port left value -> quiet right_port right ->
     value = right_reset) /\
  (forall value, quiet left_port left -> last_source right_port right value ->
     left_reset = value) /\
  (forall a b, last_source left_port left a -> last_source right_port right b -> a = b).

Theorem latest_pair_iff left right :
  (LatestVisibleWrite.latest left_port (fun bit => bit) left_reset left =
   LatestVisibleWrite.latest right_port (fun bit => bit) right_reset right) <->
  source_agreement left right.
Proof.
  split.
  - intro Equal. unfold source_agreement. repeat split.
    + intros L R.
      rewrite (latest_quiet left_port left_reset left L),
        (latest_quiet right_port right_reset right R) in Equal. exact Equal.
    + intros value L R.
      rewrite (latest_source left_port left_reset left value L),
        (latest_quiet right_port right_reset right R) in Equal. exact Equal.
    + intros value L R.
      rewrite (latest_quiet left_port left_reset left L),
        (latest_source right_port right_reset right value R) in Equal. exact Equal.
    + intros a b L R.
      rewrite (latest_source left_port left_reset left a L),
        (latest_source right_port right_reset right b R) in Equal. exact Equal.
  - intros [Neither [LeftOnly [RightOnly Both]]].
    destruct (source_cases left_port left) as [L|[a L]];
      destruct (source_cases right_port right) as [R|[b R]].
    + rewrite (latest_quiet left_port left_reset left L),
        (latest_quiet right_port right_reset right R). exact (Neither L R).
    + rewrite (latest_quiet left_port left_reset left L),
        (latest_source right_port right_reset right b R). exact (RightOnly b L R).
    + rewrite (latest_source left_port left_reset left a L),
        (latest_quiet right_port right_reset right R). exact (LeftOnly a L R).
    + rewrite (latest_source left_port left_reset left a L),
        (latest_source right_port right_reset right b R). exact (Both a b L R).
Qed.

Section Replay.
Context {LeftState RightState : Type}.
Variable left_value : LeftState -> bool.
Variable right_value : RightState -> bool.
Variable left_initial : LeftState.
Variable right_initial : RightState.
Variable left_step : Left -> LeftState -> LeftState -> Prop.
Variable right_step : Right -> RightState -> RightState -> Prop.
Hypothesis left_initial_value : left_value left_initial = left_reset.
Hypothesis right_initial_value : right_value right_initial = right_reset.
Hypothesis left_transition : forall event previous current,
  left_step event previous current ->
  left_value current = match left_port event with
    | Some value => value | None => left_value previous end.
Hypothesis right_transition : forall event previous current,
  right_step event previous current ->
  right_value current = match right_port event with
    | Some value => value | None => right_value previous end.

Theorem replay_pair_iff left right left_current right_current :
  @LatestVisibleWrite.replay Left LeftState left_initial left_step left left_current ->
  @LatestVisibleWrite.replay Right RightState right_initial right_step right right_current ->
  (left_value left_current = right_value right_current <-> source_agreement left right).
Proof.
  intros L R.
  rewrite (@LatestVisibleWrite.replay_latest bool Left left_port (fun bit => bit)
    left_reset LeftState left_value left_initial left_step left_initial_value
    left_transition left left_current L).
  rewrite (@LatestVisibleWrite.replay_latest bool Right right_port (fun bit => bit)
    right_reset RightState right_value right_initial right_step right_initial_value
    right_transition right right_current R).
  apply latest_pair_iff.
Qed.
End Replay.
End Pair.

Definition source_audit :=
  (@source_cases, @latest_quiet, @latest_source, @latest_pair_iff, @replay_pair_iff).
Print Assumptions source_audit.
End LatestBoolSources.
