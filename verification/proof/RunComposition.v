From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
Module RunComposition.



Definition samples_of (inputs : seq (VarOrder.T * seq bits)) :=
 map (fun k => map (fun vx => (vx.1, nth [::] vx.2 k)) inputs)
 (iota 0 (firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs)).
Definition input_shape ports modules (inputs : seq (VarOrder.T * seq bits)) :=
 uniq (map firrtl.LoCircuit.LoCircuit.module_id modules) && uniq (map fst inputs) &&
 (size inputs == size (filter firrtl.LoCircuit.LoCircuit.is_input ports)) &&
 all (fun p => match firrtl.LoCircuit.LoCircuit.lookup (firrtl.LoCircuit.LoCircuit.port_id p) inputs with
 | Some xs => size xs == firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs | None => false end)
 (filter firrtl.LoCircuit.LoCircuit.is_input ports).
Local Opaque firrtl.LoFormalCircuit.LoFormalCircuit.eval_module firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples.
Theorem run_from_samples choices top modules ports statements inputs initial final :
 firrtl.LoCircuit.LoCircuit.find_module top modules = Some (@FInmod VarOrder.T top ports statements) ->
 input_shape ports modules inputs = true ->
 all (firrtl.LoCircuit.LoCircuit.valid_sample ports) (samples_of inputs) = true ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::]
 (head (firrtl.LoCircuit.LoCircuit.zero_sample ports) (samples_of inputs)) true = Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top (samples_of inputs) initial = Some final ->
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs =
 Some (firrtl.LoCircuit.LoCircuit.Execution final (firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs)).
Proof.
 intros Found Shape Valid Initial Cycles.
 unfold firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit. rewrite Found.
 fold (input_shape ports modules inputs). fold (samples_of inputs).
 rewrite Shape Valid Initial Cycles. reflexivity.
Qed.
Theorem run_from_zero_first_sample choices top modules ports statements inputs initial final :
 firrtl.LoCircuit.LoCircuit.find_module top modules = Some (@FInmod VarOrder.T top ports statements) ->
 input_shape ports modules inputs = true ->
 all (firrtl.LoCircuit.LoCircuit.valid_sample ports) (samples_of inputs) = true ->
 head (firrtl.LoCircuit.LoCircuit.zero_sample ports) (samples_of inputs) = firrtl.LoCircuit.LoCircuit.zero_sample ports ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::]
 (firrtl.LoCircuit.LoCircuit.zero_sample ports) true = Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top (samples_of inputs) initial = Some final ->
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs =
 Some (firrtl.LoCircuit.LoCircuit.Execution final (firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs)).
Proof.
 intros Found Shape Valid Head Initial Cycles.
 eapply run_from_samples; [exact Found|exact Shape|exact Valid| |exact Cycles].
 by rewrite Head.
Qed.
Print Assumptions run_from_zero_first_sample.
End RunComposition.
