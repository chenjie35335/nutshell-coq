From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllCAddiTrace RFPhaseCLUIPolicy.
Module RFPhaseMixedMAllCLUITrace.


Definition allowed:=NutProof.RFPhaseCLUIPolicy.RFPhaseCLUIPolicy.policy NutProof.RFPhaseMixedMAllCAddiTrace.RFPhaseMixedMAllCAddiTrace.allowed.
(* Concrete instruction-domain extension. Its residual instruction/FU cuts
   are intermediate proof obligations, not a minimal final environment. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(NutProof.RFPhaseCLUIPolicy.RFPhaseCLUIPolicy.active_handler choices NutProof.RFPhaseMixedMAllCAddiTrace.RFPhaseMixedMAllCAddiTrace.allowed(NutProof.RFPhaseMixedMAllCAddiTrace.RFPhaseMixedMAllCAddiTrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllCAddiTrace.RFPhaseMixedMAllCAddiTrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(NutProof.RFPhaseCLUIPolicy.RFPhaseCLUIPolicy.legacy_history_included choices NutProof.RFPhaseMixedMAllCAddiTrace.RFPhaseMixedMAllCAddiTrace.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllCAddiTrace.RFPhaseMixedMAllCAddiTrace.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(NutProof.RFPhaseCLUIPolicy.RFPhaseCLUIPolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMAllCAddiTrace.RFPhaseMixedMAllCAddiTrace.allowed). Qed.
End RFPhaseMixedMAllCLUITrace.
