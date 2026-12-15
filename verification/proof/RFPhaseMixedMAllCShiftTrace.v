From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllCAddiwTrace RFPhaseCShiftPolicy.
Module RFPhaseMixedMAllCShiftTrace.


Definition allowed:=RFPhaseCShiftPolicy.RFPhaseCShiftPolicy.policy RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed.
(* Preserve the complete inherited M/FENCE/CLUI domain and add actual
   C.SLLI/C.SRLI/C.SRAI in WB FU0. Other inherited cuts remain intermediate obligations. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(RFPhaseCShiftPolicy.RFPhaseCShiftPolicy.active_handler choices RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed(RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(RFPhaseCShiftPolicy.RFPhaseCShiftPolicy.legacy_history_included choices RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(RFPhaseCShiftPolicy.RFPhaseCShiftPolicy.legacy_run_included choices initial whole RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed). Qed.
Print Assumptions active_handler.
End RFPhaseMixedMAllCShiftTrace.
