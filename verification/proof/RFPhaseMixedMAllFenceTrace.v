From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllCLUITrace RFPhaseFencePolicy.
Module RFPhaseMixedMAllFenceTrace.


Definition allowed:=NutProof.RFPhaseFencePolicy.RFPhaseFencePolicy.policy NutProof.RFPhaseMixedMAllCLUITrace.RFPhaseMixedMAllCLUITrace.allowed.
(* Preserve every CLUI Legacy branch and add actual FENCE no-write for any
   encoded rd/rs1. Other inherited domain cuts remain intermediate obligations. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(NutProof.RFPhaseFencePolicy.RFPhaseFencePolicy.active_handler choices NutProof.RFPhaseMixedMAllCLUITrace.RFPhaseMixedMAllCLUITrace.allowed(NutProof.RFPhaseMixedMAllCLUITrace.RFPhaseMixedMAllCLUITrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllCLUITrace.RFPhaseMixedMAllCLUITrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(NutProof.RFPhaseFencePolicy.RFPhaseFencePolicy.legacy_history_included choices NutProof.RFPhaseMixedMAllCLUITrace.RFPhaseMixedMAllCLUITrace.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllCLUITrace.RFPhaseMixedMAllCLUITrace.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(NutProof.RFPhaseFencePolicy.RFPhaseFencePolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMAllCLUITrace.RFPhaseMixedMAllCLUITrace.allowed). Qed.
End RFPhaseMixedMAllFenceTrace.
