From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit.

Module LoRunSamplesInversion.



Local Opaque firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma successful_run_samples choices top modules inputs result :
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs = Some result ->
 exists sample initial samples,
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::] sample true = Some initial /\
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top samples initial = Some (firrtl.LoCircuit.LoCircuit.final_state result).
Proof.
  unfold firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit.
  case Found: (firrtl.LoCircuit.LoCircuit.find_module top modules) => [m|] //.
  destruct m as [identifier ports statements|identifier ports statements]; last discriminate.
  case Header: (uniq (map firrtl.LoCircuit.LoCircuit.module_id modules) && uniq (map fst inputs) &&
    (size inputs == size (filter firrtl.LoCircuit.LoCircuit.is_input ports)) &&
    all (fun p => match firrtl.LoCircuit.LoCircuit.lookup (firrtl.LoCircuit.LoCircuit.port_id p) inputs with
      | Some xs => size xs == firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs | None => false end)
      (filter firrtl.LoCircuit.LoCircuit.is_input ports)); last discriminate.
  set samples := map (fun k => map (fun vx => (vx.1, nth [::] vx.2 k)) inputs)
    (iota 0 (firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs)).
  case Samples: (all (firrtl.LoCircuit.LoCircuit.valid_sample ports) samples); last discriminate.
  case Initial: (firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::]
    (head (firrtl.LoCircuit.LoCircuit.zero_sample ports) samples) true) => [initial|] //.
  case Run: (firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top samples initial) => [final|] //.
  move=> [= <-].
  exists (head (firrtl.LoCircuit.LoCircuit.zero_sample ports) samples), initial, samples.
  exact (conj Initial Run).
Qed.
Print Assumptions successful_run_samples.
End LoRunSamplesInversion.
