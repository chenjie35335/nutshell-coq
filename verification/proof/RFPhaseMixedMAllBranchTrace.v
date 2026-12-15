From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllWordShiftTrace RFPhaseBranchPolicy.
Module RFPhaseMixedMAllBranchTrace.


Definition allowed:=NutProof.RFPhaseBranchPolicy.RFPhaseBranchPolicy.policy NutProof.RFPhaseMixedMAllWordShiftTrace.RFPhaseMixedMAllWordShiftTrace.allowed.
(* Concrete instruction-domain extension. Its residual instruction/FU cuts
   are intermediate proof obligations, not a minimal final environment. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(NutProof.RFPhaseBranchPolicy.RFPhaseBranchPolicy.active_handler choices NutProof.RFPhaseMixedMAllWordShiftTrace.RFPhaseMixedMAllWordShiftTrace.allowed(NutProof.RFPhaseMixedMAllWordShiftTrace.RFPhaseMixedMAllWordShiftTrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllWordShiftTrace.RFPhaseMixedMAllWordShiftTrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(NutProof.RFPhaseBranchPolicy.RFPhaseBranchPolicy.legacy_history_included choices NutProof.RFPhaseMixedMAllWordShiftTrace.RFPhaseMixedMAllWordShiftTrace.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllWordShiftTrace.RFPhaseMixedMAllWordShiftTrace.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(NutProof.RFPhaseBranchPolicy.RFPhaseBranchPolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMAllWordShiftTrace.RFPhaseMixedMAllWordShiftTrace.allowed). Qed.
End RFPhaseMixedMAllBranchTrace.
