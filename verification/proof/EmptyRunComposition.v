From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoEvaluation.
Definition initial_input_shape ps ms (inputs:seq(VarOrder.T*seq BValueType.t)) :=
 uniq(map FC.module_id ms) && uniq(map fst inputs) &&
 (size inputs==size(filter FC.is_input ps)) &&
 all(fun p=>match FC.lookup (FC.port_id p) inputs with
  Some xs=>size xs==0 | None=>false end)(filter FC.is_input ps).
Lemma empty_run_from_initial choices top ms ps ss inputs state :
 FC.find_module top ms=Some(@FInmod VarOrder.T top ps ss) ->
 FR.input_count inputs=0%nat -> initial_input_shape ps ms inputs=true ->
 FR.eval_module choices FF.Initial (size ms) ms top [::] [::] (FC.zero_sample ps) true=Some state ->
 FR.run_circuit choices (@Fcircuit VarOrder.T top ms) inputs=Some(FC.Execution state 0).
Proof.
 intros Found Count Shape Initial.
 unfold FR.run_circuit. rewrite Found Count.
 change((if initial_input_shape ps ms inputs then
  match FR.eval_module choices FF.Initial (size ms) ms top [::] [::] (FC.zero_sample ps) true with
  | Some initial=>Some(FC.Execution initial 0) | None=>None end
  else None)=Some(FC.Execution state 0)).
 rewrite Shape Initial. reflexivity.
Qed.
Print Assumptions empty_run_from_initial.
