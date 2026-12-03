From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit.

Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.

Fixpoint observation_after_samples (initial_phase : F.formal_phase) index
  (samples : seq C.sample) : F.formal_phase :=
  match samples with
  | [::] => initial_phase
  | _ :: tail => observation_after_samples (F.Cycle index) index.+1 tail
  end.

Lemma observation_after_samples_count samples : forall initial_phase index,
  observation_after_samples initial_phase index samples =
  match size samples with O => initial_phase | S k => F.Cycle (index + k) end.
Proof.
  elim: samples => [|sample samples IH] initial_phase index //=.
  rewrite IH. case: (size samples) => [|k] /=.
  - by rewrite addn0.
  - by rewrite addSn addnS.
Qed.

Lemma execute_samples_preserves_observation choices modules top
  (P : F.formal_phase -> C.circuit_state -> Prop)
  (Evaluation : forall phase previous sample resetting states,
    R.eval_module choices phase (size modules) modules top [::] previous sample resetting =
      Some states -> P phase states) samples :
  forall phase index initial final,
  P phase initial ->
  R.execute_samples choices index modules top samples initial = Some final ->
  P (observation_after_samples phase index samples) final.
Proof.
  elim: samples => [|sample samples IH] phase index initial final Initial /=.
  - by move=> [= <-].
  - case Step: (R.eval_module choices (F.Cycle index) (size modules) modules top
      [::] initial sample false) => [next|] //.
    move=> Run. apply (IH (F.Cycle index) index.+1 next final).
    + exact (Evaluation _ _ _ _ _ Step).
    + exact Run.
Qed.

(* A rule over actual successful evaluations, not an added trace assumption.
   The evaluator obligation is discharged independently for a target circuit. *)
Theorem successful_run_observation choices top modules inputs result
  (P : F.formal_phase -> C.circuit_state -> Prop) :
  (forall phase previous sample resetting states,
    R.eval_module choices phase (size modules) modules top [::] previous sample resetting =
      Some states -> P phase states) ->
  R.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs = Some result ->
  P (R.observation_phase inputs) (C.final_state result).
Proof.
  move=> Evaluation. unfold R.run_circuit.
  case Found: (C.find_module top modules) => [m|] //.
  destruct m as [identifier ports statements|identifier ports statements]; last discriminate.
  case Header: (uniq (map C.module_id modules) && uniq (map fst inputs) &&
    (size inputs == size (filter C.is_input ports)) &&
    all (fun p => match C.lookup (C.port_id p) inputs with
      | Some xs => size xs == R.input_count inputs | None => false end)
      (filter C.is_input ports)); last discriminate.
  set samples := map (fun k => map (fun vx => (vx.1, nth [::] vx.2 k)) inputs)
    (iota 0 (R.input_count inputs)).
  case Samples: (all (C.valid_sample ports) samples); last discriminate.
  case Initial: (R.eval_module choices F.Initial (size modules) modules top [::] [::]
    (head (C.zero_sample ports) samples) true) => [initial|] //.
  case Run: (R.execute_samples choices 0 modules top samples initial) => [final|] //.
  move=> [= <-].
  have Holds := execute_samples_preserves_observation choices modules top P Evaluation
    samples F.Initial 0 initial final (Evaluation _ _ _ _ _ Initial) Run.
  rewrite observation_after_samples_count in Holds.
  have Count : size samples = R.input_count inputs.
  { unfold samples. by rewrite size_map size_iota. }
  rewrite Count in Holds.
  unfold R.observation_phase. case: (R.input_count inputs) Holds => [|k] Holds //=.
Qed.

Print Assumptions execute_samples_preserves_observation.
Print Assumptions successful_run_observation.
