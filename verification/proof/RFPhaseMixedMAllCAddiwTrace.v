From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllCAndiTrace RFPhaseCAddiwPolicy.
Module RFPhaseMixedMAllCAddiwTrace.
Module Legacy:=RFPhaseMixedMAllCAndiTrace.RFPhaseMixedMAllCAndiTrace.
Module M:=RFPhaseCAddiwPolicy.RFPhaseCAddiwPolicy.
Definition allowed:=M.policy Legacy.allowed.
(* Preserve the complete inherited M/FENCE/CLUI domain and add actual
   C.ADDIW in WB FU0. Other inherited cuts remain intermediate obligations. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(M.active_handler choices Legacy.allowed(Legacy.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported Legacy.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(M.legacy_history_included choices Legacy.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole Legacy.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(M.legacy_run_included choices initial whole Legacy.allowed). Qed.
Print Assumptions active_handler.
End RFPhaseMixedMAllCAddiwTrace.
