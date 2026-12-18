From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalExpr
  LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoLegalPrefixState.
From NutFixed Require Import UpdatedStatic ResetExecution.

Module PrefixInvariant.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P := LoFormalVerification.LoFormalVerification.
Module A := LoRunPrefixSamples.LoRunPrefixSamples.
Module B := LoLegalPrefixState.LoLegalPrefixState.

Lemma take_last (T:Type) (d:T) (xs:seq T) n : n < size xs ->
 take n.+1 xs = take n xs ++ [::nth d xs n].
Proof.
 move=> Lt. by rewrite (take_nth d Lt) -cats1.
Qed.
Lemma phase_at inputs k : k < R.input_count inputs ->
 R.observation_phase (P.prefix_inputs k.+1 inputs) = F.Cycle k.
Proof.
 move=> Bound. unfold R.observation_phase. rewrite A.prefix_count (minn_idPl Bound).
 reflexivity.
Qed.

Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
(* Invariant n refers to the state after exactly n actual samples.
   No assumption is applied to the separate Initial evaluation. *)
Theorem run choices inputs result
 (scope : F.formal_phase -> C.circuit_state -> Prop)
 (invariant : nat -> C.circuit_state -> Prop)
 (Init : forall sample states,
   R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
   invariant 0 states)
 (Step : forall k previous sample states,
   k < R.input_count inputs ->
   invariant k previous ->
   R.eval_module choices (F.Cycle k) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
   scope (F.Cycle k) states -> invariant k.+1 states) :
 generated_lo_run choices inputs = Some result ->
 P.assumptions_along generated_lo_circuit choices inputs scope ->
 invariant (R.input_count inputs) (C.final_state result).
Proof.
 move=> Run Along.
 have [initial [Start Execute]] := A.successful_run_exact_samples _ _ _ _ _ _ _
   nutcore_top_lookup (ResetExecution.generated_run_original choices inputs result Run).
 have Count : size (A.samples inputs) = R.input_count inputs.
 { unfold A.samples. by rewrite size_map size_iota. }
 have Prefix : forall n states, n <= R.input_count inputs ->
   R.execute_samples choices 0 [::lo_module_0] (0%num) (take n (A.samples inputs)) initial =
     Some states -> invariant n states.
 { elim=> [|k IH] states Bound Trace.
   - rewrite take0 in Trace. cbn [R.execute_samples] in Trace.
     move: Trace=> [= <-]. exact (Init _ _ Start).
   - have Legal := B.assumptions_at_actual_prefix _ _ _ _ _ _ _ _ _ _
       nutcore_top_lookup Along Start (ltn0Sn k) Bound Trace.
     rewrite (phase_at inputs k Bound) in Legal.
     have Lt : k < size (A.samples inputs) by rewrite Count.
     have Le := ltnW Lt.
     rewrite (take_last _ [::] _ _ Lt) R.execute_samples_append add0n size_take in Trace.
     case Lk: (k < size (A.samples inputs)) in Trace; last by rewrite Lk in Lt.
     case Prev: (R.execute_samples choices 0 [::lo_module_0] (0%num) (take k (A.samples inputs)) initial)
       => [previous|] in Trace; last discriminate.
     cbn [R.execute_samples] in Trace.
     case Eval: (R.eval_module choices (F.Cycle k) 1 [::lo_module_0] (0%num) [::] previous
       (nth [::] (A.samples inputs) k) false) => [next|] in Trace; last discriminate.
     have Eq := Some_inj Trace. subst next.
     exact (Step k previous _ states Bound (IH previous (ltnW Bound) Prev) Eval Legal). }
 apply (Prefix _ _ (leqnn _)). rewrite -Count take_size. exact Execute.
Qed.
Print Assumptions run.
End PrefixInvariant.
