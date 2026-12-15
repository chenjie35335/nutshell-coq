From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import LoRunPrefixSamples.
Module LoLegalPrefixState.




Theorem assumptions_at_actual_prefix choices top modules ports statements inputs holds initial j states :
 firrtl.LoCircuit.LoCircuit.find_module top modules=Some (@FInmod VarOrder.T top ports statements) ->
 firrtl.LoFormalVerification.LoFormalVerification.assumptions_along (@Fcircuit VarOrder.T top modules) choices inputs holds ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::] (head (firrtl.LoCircuit.LoCircuit.zero_sample ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 0 < j -> j <= firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top (take j (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) initial=Some states ->
 holds (firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase (firrtl.LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)) states.
Proof.
 move=> Lookup Along Initialize Positive Bound Execute.
 have [result [Run Holds]]:=firrtl.LoFormalVerification.LoFormalVerification.assumptions_along_prefix_success _ _ _ _ _ Along Positive Bound.
 have [prefix_initial [PrefixInitialize PrefixExecute]]:=NutProof.LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples _ _ _ _ _ _ _ Lookup Run.
 rewrite (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.prefix_samples _ _ Bound) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.positive_head_take _ _ _ _ Positive) Initialize in PrefixInitialize.
 have Equal:=Some_inj PrefixInitialize. subst prefix_initial.
 rewrite (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.prefix_samples _ _ Bound) Execute in PrefixExecute.
 have Equal:=Some_inj PrefixExecute. subst states. exact Holds.
Qed.
Print Assumptions assumptions_at_actual_prefix.
End LoLegalPrefixState.
