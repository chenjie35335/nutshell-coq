From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit.

Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.

From NutProof Require Import LoRunObservation.

(* This rule exposes, rather than assumes away, the reachable-state step.
   Both adapter obligations must be proved from the actual DUT transition. *)
Lemma ibf_execute_samples_inductive_invariant choices modules top
 (P : F.formal_phase -> C.circuit_state -> Prop)
 (Step : forall previous_phase index previous sample next,
  P previous_phase previous ->
  R.eval_module choices (F.Cycle index) (size modules) modules top [::]
   previous sample false = Some next -> P (F.Cycle index) next) samples :
 forall phase index initial final,
 P phase initial ->
 R.execute_samples choices index modules top samples initial = Some final ->
 P (observation_after_samples phase index samples) final.
Proof.
 elim: samples => [|sample samples IH] phase index initial final Initial /=.
 - by move=> [= <-].
 - case Evaluation: (R.eval_module choices (F.Cycle index) (size modules) modules top
   [::] initial sample false) => [next|] //.
   move=> Run. apply (IH (F.Cycle index) index.+1 next final).
   + exact (Step phase index initial sample next Initial Evaluation).
   + exact Run.
Qed.

Theorem ibf_successful_run_inductive_invariant choices top modules inputs result
 (P : F.formal_phase -> C.circuit_state -> Prop)
 (Initialize : forall sample initial,
  R.eval_module choices F.Initial (size modules) modules top [::] [::] sample true = Some initial -> P F.Initial initial)
 (Step : forall previous_phase index previous sample next,
  P previous_phase previous ->
  R.eval_module choices (F.Cycle index) (size modules) modules top [::]
   previous sample false = Some next -> P (F.Cycle index) next) :
 R.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs = Some result ->
 P (R.observation_phase inputs) (C.final_state result).
Proof.
  unfold R.run_circuit.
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
  have Holds := ibf_execute_samples_inductive_invariant choices modules top P Step
    samples F.Initial 0 initial final (Initialize _ _ Initial) Run.
  rewrite observation_after_samples_count in Holds.
  have Count : size samples = R.input_count inputs.
  { unfold samples. by rewrite size_map size_iota. }
  rewrite Count in Holds.
  unfold R.observation_phase. case: (R.input_count inputs) Holds => [|k] Holds //=.
Qed.

Print Assumptions ibf_execute_samples_inductive_invariant.
Print Assumptions ibf_successful_run_inductive_invariant.
