From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit.

Module CSRPortPairs.



From NutProof Require Import LoRunObservation.

Section Trace.
Variable gates : option LoCircuit.LoCircuit.circuit_state -> option LoCircuit.LoCircuit.circuit_state -> LoCircuit.LoCircuit.circuit_state -> Prop.

(* Monitor only the states produced by this input trace. *)
Fixpoint quiet_samples choices index modules top samples older previous : Prop :=
 match samples with
 | [::] => True
 | sample :: rest =>
   forall next, LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle index) (size modules) modules top
    [::] previous sample false = Some next ->
    gates older (Some previous) next /\ quiet_samples choices index.+1 modules top rest (Some previous) next
 end.
Definition protocol choices top modules inputs : Prop :=
 forall identifier ports statements,
 LoCircuit.LoCircuit.find_module top modules = Some (@FInmod VarOrder.T identifier ports statements) ->
 let samples := map (fun k => map (fun vx => (vx.1, nth [::] vx.2 k)) inputs)
     (iota 0 (LoFormalCircuit.LoFormalCircuit.input_count inputs)) in
 forall initial,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::]
    (head (LoCircuit.LoCircuit.zero_sample ports) samples) true = Some initial ->
 gates None None initial /\ quiet_samples choices 0 modules top samples None initial.

(* This rule exposes, rather than assumes away, the reachable-state step.
   Both adapter obligations must be proved from the actual DUT transition. *)
Lemma quiet_execute_samples_inductive_invariant choices modules top
 (P : firrtl.LoFormalExpr.LoFormalExpr.formal_phase -> option LoCircuit.LoCircuit.circuit_state -> LoCircuit.LoCircuit.circuit_state -> Prop)
 (Step : forall previous_phase index older previous sample next,
  P previous_phase older previous ->
  firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) (size modules) modules top [::]
   previous sample false = Some next -> gates older (Some previous) next -> P (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) (Some previous) next) samples :
 forall phase index older initial final,
 P phase older initial -> quiet_samples choices index modules top samples older initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices index modules top samples initial = Some final ->
 exists prior, P (observation_after_samples phase index samples) prior final.
Proof.
 elim: samples => [|sample samples IH] phase index older initial final Initial Quiet /=.
 - move=> [= <-]. by exists older.
 - case Evaluation: (firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) (size modules) modules top
   [::] initial sample false) => [next|] //.
   have [Here Tail] := Quiet next Evaluation. move=> Run. apply (IH (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) index.+1 (Some initial) next final).
   + exact (Step phase index older initial sample next Initial Evaluation Here).
   + exact Tail.
   + exact Run.
Qed.

Theorem quiet_successful_run_inductive_invariant choices top modules inputs result
 (P : firrtl.LoFormalExpr.LoFormalExpr.formal_phase -> option LoCircuit.LoCircuit.circuit_state -> LoCircuit.LoCircuit.circuit_state -> Prop)
 (Initialize : forall sample initial,
  firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::] sample true = Some initial -> gates None None initial -> P firrtl.LoFormalExpr.LoFormalExpr.Initial None initial)
 (Step : forall previous_phase index older previous sample next,
  P previous_phase older previous ->
  firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) (size modules) modules top [::]
   previous sample false = Some next -> gates older (Some previous) next -> P (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) (Some previous) next) :
 protocol choices top modules inputs ->
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs = Some result ->
 exists prior, P (firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase inputs) prior (LoCircuit.LoCircuit.final_state result).
Proof.
  move=> Protocol. unfold firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit.
  case Found: (LoCircuit.LoCircuit.find_module top modules) => [m|] //.
  destruct m as [identifier ports statements|identifier ports statements]; last discriminate.
  case Header: (uniq (map LoCircuit.LoCircuit.module_id modules) && uniq (map fst inputs) &&
    (size inputs == size (filter LoCircuit.LoCircuit.is_input ports)) &&
    all (fun p => match LoCircuit.LoCircuit.lookup (LoCircuit.LoCircuit.port_id p) inputs with
      | Some xs => size xs == firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs | None => false end)
      (filter LoCircuit.LoCircuit.is_input ports)); last discriminate.
  set samples := map (fun k => map (fun vx => (vx.1, nth [::] vx.2 k)) inputs)
    (iota 0 (firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs)).
  case Samples: (all (LoCircuit.LoCircuit.valid_sample ports) samples); last discriminate.
  case Initial: (firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::]
    (head (LoCircuit.LoCircuit.zero_sample ports) samples) true) => [initial|] //.
  case Run: (firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top samples initial) => [final|] //.
  move=> [= <-].
  have [Here Tail] := Protocol _ _ _ Found _ Initial.
  have Holds := quiet_execute_samples_inductive_invariant choices modules top P Step
    samples firrtl.LoFormalExpr.LoFormalExpr.Initial 0 None initial final (Initialize _ _ Initial Here) Tail Run.
  rewrite observation_after_samples_count in Holds.
  have Count : size samples = firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs.
  { unfold samples. by rewrite size_map size_iota. }
  rewrite Count in Holds.
  unfold firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase. case: (firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs) Holds => [|k] Holds //=.
Qed.

Print Assumptions quiet_execute_samples_inductive_invariant.
Print Assumptions quiet_successful_run_inductive_invariant.

End Trace.
End CSRPortPairs.
