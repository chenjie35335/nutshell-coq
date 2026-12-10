From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import LoRunPrefixSamples.
Module LoLegalPrefixState.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module C:=LoCircuit.LoCircuit.
Module P:=LoFormalVerification.LoFormalVerification.
Module S:=LoRunPrefixSamples.LoRunPrefixSamples.
Theorem assumptions_at_actual_prefix choices top modules ports statements inputs holds initial j states :
 C.find_module top modules=Some (@FInmod VarOrder.T top ports statements) ->
 P.assumptions_along (@Fcircuit VarOrder.T top modules) choices inputs holds ->
 R.eval_module choices LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::] (head (C.zero_sample ports) (S.samples inputs)) true=Some initial ->
 0 < j -> j <= R.input_count inputs ->
 R.execute_samples choices 0 modules top (take j (S.samples inputs)) initial=Some states ->
 holds (R.observation_phase (P.prefix_inputs j inputs)) states.
Proof.
 move=> Lookup Along Initialize Positive Bound Execute.
 have [result [Run Holds]]:=P.assumptions_along_prefix_success _ _ _ _ _ Along Positive Bound.
 have [prefix_initial [PrefixInitialize PrefixExecute]]:=S.successful_run_exact_samples _ _ _ _ _ _ _ Lookup Run.
 rewrite (S.prefix_samples _ _ Bound) (S.positive_head_take _ _ _ _ Positive) Initialize in PrefixInitialize.
 have Equal:=Some_inj PrefixInitialize. subst prefix_initial.
 rewrite (S.prefix_samples _ _ Bound) Execute in PrefixExecute.
 have Equal:=Some_inj PrefixExecute. subst states. exact Holds.
Qed.
Print Assumptions assumptions_at_actual_prefix.
End LoLegalPrefixState.
