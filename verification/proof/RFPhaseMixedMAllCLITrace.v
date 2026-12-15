From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllCRegisterAddTrace RFPhaseCLIPolicy.
Module RFPhaseMixedMAllCLITrace.


Definition allowed:=NutProof.RFPhaseCLIPolicy.RFPhaseCLIPolicy.policy NutProof.RFPhaseMixedMAllCRegisterAddTrace.RFPhaseMixedMAllCRegisterAddTrace.allowed.
(* Concrete instruction-domain extension. Its residual instruction/FU cuts
   are intermediate proof obligations, not a minimal final environment. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(NutProof.RFPhaseCLIPolicy.RFPhaseCLIPolicy.active_handler choices NutProof.RFPhaseMixedMAllCRegisterAddTrace.RFPhaseMixedMAllCRegisterAddTrace.allowed(NutProof.RFPhaseMixedMAllCRegisterAddTrace.RFPhaseMixedMAllCRegisterAddTrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllCRegisterAddTrace.RFPhaseMixedMAllCRegisterAddTrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(NutProof.RFPhaseCLIPolicy.RFPhaseCLIPolicy.legacy_history_included choices NutProof.RFPhaseMixedMAllCRegisterAddTrace.RFPhaseMixedMAllCRegisterAddTrace.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllCRegisterAddTrace.RFPhaseMixedMAllCRegisterAddTrace.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(NutProof.RFPhaseCLIPolicy.RFPhaseCLIPolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMAllCRegisterAddTrace.RFPhaseMixedMAllCRegisterAddTrace.allowed). Qed.
End RFPhaseMixedMAllCLITrace.
