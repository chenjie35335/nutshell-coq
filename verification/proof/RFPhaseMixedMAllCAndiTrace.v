From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllFenceTrace RFPhaseCAndiPolicy.
Module RFPhaseMixedMAllCAndiTrace.


Definition allowed:=NutProof.RFPhaseCAndiPolicy.RFPhaseCAndiPolicy.policy NutProof.RFPhaseMixedMAllFenceTrace.RFPhaseMixedMAllFenceTrace.allowed.
(* Preserve the complete inherited M/FENCE/CLUI domain and add actual
   C.ANDI in WB FU0. Other inherited cuts remain intermediate obligations. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(NutProof.RFPhaseCAndiPolicy.RFPhaseCAndiPolicy.active_handler choices NutProof.RFPhaseMixedMAllFenceTrace.RFPhaseMixedMAllFenceTrace.allowed(NutProof.RFPhaseMixedMAllFenceTrace.RFPhaseMixedMAllFenceTrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllFenceTrace.RFPhaseMixedMAllFenceTrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(NutProof.RFPhaseCAndiPolicy.RFPhaseCAndiPolicy.legacy_history_included choices NutProof.RFPhaseMixedMAllFenceTrace.RFPhaseMixedMAllFenceTrace.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllFenceTrace.RFPhaseMixedMAllFenceTrace.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(NutProof.RFPhaseCAndiPolicy.RFPhaseCAndiPolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMAllFenceTrace.RFPhaseMixedMAllFenceTrace.allowed). Qed.
Print Assumptions active_handler.
End RFPhaseMixedMAllCAndiTrace.
