From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTFrontendAssumeOpcode DUTFrontendPipelineWitness.
Module DUTFrontendCapturedOpcode.
Theorem captured_predicate_non_atomic choices id store :
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store ->
 Store.acc 46224%num store=[::true] ->
 low 7(Store.acc 47213%num store)<>from_nat 7 47.
Proof.
 intros [older [inputs [states [entry [view [History [Same Capture]]]]]]] Accepted.
 subst store. exact (DUTFrontendAssumeOpcode.DUTFrontendAssumeOpcode.predicate_true_non_atomic view Accepted).
Qed.
Print Assumptions captured_predicate_non_atomic.
End DUTFrontendCapturedOpcode.
