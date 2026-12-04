From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.

Module LoRunSampleCountInversion.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Local Opaque R.eval_module.

Lemma successful_run_samples_count choices top modules inputs result :
 R.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs = Some result ->
 exists sample initial samples,
 R.eval_module choices F.Initial (size modules) modules top [::] [::] sample true = Some initial /\
 R.execute_samples choices 0 modules top samples initial = Some (C.final_state result) /\
 size samples = R.input_count inputs.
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
 exists (head (C.zero_sample ports) samples), initial, samples.
 split; first exact Initial.
 split; first exact Run.
 unfold samples. by rewrite size_map size_iota.
Qed.

(* Expose the nonempty execution without specializing a large circuit in
   an option/list case-analysis tactic. *)
Lemma successful_run_nonempty_samples choices top modules inputs result :
 0 < R.input_count inputs ->
 R.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs = Some result ->
 exists reset_sample initial sample samples,
 R.eval_module choices F.Initial (size modules) modules top [::] [::]
   reset_sample true = Some initial /\
 R.execute_samples choices 0 modules top (sample::samples) initial = Some (C.final_state result).
Proof.
 move=> Positive Run.
 have [reset_sample [initial [samples [Initialize [Execute Count]]]]] :=
   successful_run_samples_count choices top modules inputs result Run.
 destruct samples as [|sample samples].
 - cbn in Count. rewrite -Count in Positive. discriminate Positive.
 - exists reset_sample, initial, sample, samples. exact (conj Initialize Execute).
Qed.

(* Empty input histories finish at the true Initial evaluator result.
   No hardware edge view is manufactured for initialization. *)
Lemma successful_run_zero_initial choices top modules inputs result :
 R.input_count inputs = 0 ->
 R.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs = Some result ->
 exists reset_sample,
 R.eval_module choices F.Initial (size modules) modules top [::] [::]
   reset_sample true = Some (C.final_state result).
Proof.
 move=> Zero Run.
 have [reset_sample [initial [samples [Initialize [Execute Count]]]]] :=
   successful_run_samples_count choices top modules inputs result Run.
 rewrite Zero in Count. destruct samples as [|sample samples]; last discriminate Count.
 cbn [R.execute_samples] in Execute.
 have Equal := Some_inj Execute.
 exists reset_sample. exact (Logic.eq_trans Initialize (f_equal Some Equal)).
Qed.

Print Assumptions successful_run_samples_count.
Print Assumptions successful_run_nonempty_samples.
Print Assumptions successful_run_zero_initial.
End LoRunSampleCountInversion.
