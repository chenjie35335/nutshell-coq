From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllCLITrace RFPhaseCAddiPolicy.
Module RFPhaseMixedMAllCAddiTrace.


Definition allowed:=NutProof.RFPhaseCAddiPolicy.RFPhaseCAddiPolicy.policy NutProof.RFPhaseMixedMAllCLITrace.RFPhaseMixedMAllCLITrace.allowed.
(* Concrete instruction-domain extension. Its residual instruction/FU cuts
   are intermediate proof obligations, not a minimal final environment. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(NutProof.RFPhaseCAddiPolicy.RFPhaseCAddiPolicy.active_handler choices NutProof.RFPhaseMixedMAllCLITrace.RFPhaseMixedMAllCLITrace.allowed(NutProof.RFPhaseMixedMAllCLITrace.RFPhaseMixedMAllCLITrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllCLITrace.RFPhaseMixedMAllCLITrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(NutProof.RFPhaseCAddiPolicy.RFPhaseCAddiPolicy.legacy_history_included choices NutProof.RFPhaseMixedMAllCLITrace.RFPhaseMixedMAllCLITrace.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllCLITrace.RFPhaseMixedMAllCLITrace.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(NutProof.RFPhaseCAddiPolicy.RFPhaseCAddiPolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMAllCLITrace.RFPhaseMixedMAllCLITrace.allowed). Qed.
End RFPhaseMixedMAllCAddiTrace.
