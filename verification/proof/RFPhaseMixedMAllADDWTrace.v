From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllZeroTrace RFPhaseADDWPolicy.
Module RFPhaseMixedMAllADDWTrace.


Definition allowed:=NutProof.RFPhaseADDWPolicy.RFPhaseADDWPolicy.policy NutProof.RFPhaseMixedMAllZeroTrace.RFPhaseMixedMAllZeroTrace.allowed.
(* Concrete instruction-domain extension. Its residual instruction/FU cuts
   are intermediate proof obligations, not a minimal final environment. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(NutProof.RFPhaseADDWPolicy.RFPhaseADDWPolicy.active_handler choices NutProof.RFPhaseMixedMAllZeroTrace.RFPhaseMixedMAllZeroTrace.allowed(NutProof.RFPhaseMixedMAllZeroTrace.RFPhaseMixedMAllZeroTrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllZeroTrace.RFPhaseMixedMAllZeroTrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(NutProof.RFPhaseADDWPolicy.RFPhaseADDWPolicy.legacy_history_included choices NutProof.RFPhaseMixedMAllZeroTrace.RFPhaseMixedMAllZeroTrace.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllZeroTrace.RFPhaseMixedMAllZeroTrace.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(NutProof.RFPhaseADDWPolicy.RFPhaseADDWPolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMAllZeroTrace.RFPhaseMixedMAllZeroTrace.allowed). Qed.
End RFPhaseMixedMAllADDWTrace.
