From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMCNoExceptionExecutionDomain FrontendIMCLegalInstructionDomain DUTFrontendPipelineExecution.

Module IMCLegalNoExceptionExecutionDomain.

(* Actual valid exception events only: candidates in bubbles remain free. *)
Definition dut_clear (store : Store.t) : Prop :=
  is_zero (Store.acc 1297%num store) = true ->
  is_zero (Store.acc 41496%num store) = false ->
  is_zero (Store.acc 42038%num store) = true.
Definition reference_clear (store : Store.t) : Prop :=
  is_zero (Store.acc 8902%num store) = true ->
  is_zero (Store.acc 9772%num store) = false ->
  is_zero (Store.acc 14810%num store) = true.
Definition external_irq_clear (store : Store.t) : Prop :=
  Store.acc 43594%num store = [::false] /\
  Store.acc 44340%num store = [::false] /\
  Store.acc 44346%num store = [::false].
(* The current export ties these three external interrupt sinks to zero.
   Keep their explicit boundary here; a separate actual-node proof discharges
   it for this export rather than assuming an unrelated event output. *)
Definition domain choices initial whole : Prop :=
  FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole /\
  forall id store, DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id store ->
    dut_clear store /\ reference_clear store /\ external_irq_clear store.

Lemma imc_domain choices initial whole :
  domain choices initial whole -> FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Proof. by move=>[IM _]. Qed.
Lemma reached_dut_clear choices initial whole id store :
  domain choices initial whole -> DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id store ->
  dut_clear store.
Proof. move=>[_ Events] Reached. exact (proj1 (Events id store Reached)). Qed.
Lemma reached_reference_clear choices initial whole id store :
  domain choices initial whole -> DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id store ->
  reference_clear store.
Proof. move=>[_ Events] Reached. exact (proj1 (proj2 (Events id store Reached))). Qed.
Theorem normal_domain_included choices initial whole:
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial whole ->domain choices initial whole.
Proof.
 move=>[Frontend Events]. split;last exact Events.
 move=>id store Reach Gate.
 exact(Frontend id store Reach Gate).
Qed.
End IMCLegalNoExceptionExecutionDomain.
