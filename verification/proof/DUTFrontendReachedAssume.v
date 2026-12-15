From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRunPrefixSamples LoLegalPrefixState DUTFrontendPipelineExecution DUTFrontendOriginalAssume DUTFrontendCaptureAssumeGate DUTFrontendPipelineWitness.
Module DUTFrontendReachedAssume.

Theorem reached_capture_predicate choices inputs initial id store :
 LoFormalCircuit.LoFormalCircuit.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::] (head (OX_C.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) id store ->
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store ->
 Store.acc (46224%num) store=[::true].
Proof.
 move=> Initialize Along [prefix [suffix [states [state [Whole [Length [Execute [Root Same]]]]]]]] Capture.
 have Count : size (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)=OX_R.input_count inputs by rewrite /NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples size_map size_iota.
 have Bound : id.+1 <= OX_R.input_count inputs.
 { rewrite -Count Whole seq.size_cat -Length. exact (leq_addr _ _). }
 have Take : take id.+1 (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)=prefix.
 { rewrite Whole. apply take_size_cat. exact Length. }
 have PrefixExecute : OX_R.execute_samples choices 0 [::lo_module_0] (0%num) (take id.+1 (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) initial=Some states by rewrite Take.
 have Holds:=LoLegalPrefixState.LoLegalPrefixState.assumptions_at_actual_prefix choices (0%num) [::lo_module_0] lo_module_0_ports lo_module_0_stmts inputs (lo_all_assumptions choices) initial id.+1 states x0_top_lookup Along Initialize (ltn0Sn id) Bound PrefixExecute.
 have Phase : OX_R.observation_phase (OX_P.prefix_inputs id.+1 inputs)=OX_F.Cycle id.
 { unfold OX_R.observation_phase. rewrite NutProof.LoRunPrefixSamples.LoRunPrefixSamples.prefix_count (minn_idPl Bound). reflexivity. }
 rewrite Phase in Holds.
 have [Valid Reset]:=DUTFrontendCaptureAssumeGate.DUTFrontendCaptureAssumeGate.actual_capture_gate _ _ _ Capture.
 subst store.
 have Local:=OX_P.all_instances_at_root _ _ _ _ _ _ _ _ _ _ _ Holds x0_top_lookup Root.
 have [_ Value]:=Local (DUTFrontendOriginalAssume.DUTFrontendOriginalAssume.enabled choices (OX_F.Cycle id) state Valid Reset).
 change (Some (Store.acc (46224%num) (OX_C.current_values state))=Some [::true]) in Value.
 exact (Some_inj Value).
Qed.
Print Assumptions reached_capture_predicate.
End DUTFrontendReachedAssume.
