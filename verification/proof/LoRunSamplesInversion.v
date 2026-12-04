From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit.

Module LoRunSamplesInversion.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Local Opaque R.eval_module.
Lemma successful_run_samples choices top modules inputs result :
 R.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs = Some result ->
 exists sample initial samples,
 R.eval_module choices F.Initial (size modules) modules top [::] [::] sample true = Some initial /\
 R.execute_samples choices 0 modules top samples initial = Some (C.final_state result).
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
  exact (conj Initial Run).
Qed.
Print Assumptions successful_run_samples.
End LoRunSamplesInversion.
