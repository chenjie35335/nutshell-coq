From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMULComparisonTrace RFPhaseImmediateComparisonPolicy.
Module RFPhaseMixedMULComparisonImmediateTrace.


Definition allowed:=NutProof.RFPhaseImmediateComparisonPolicy.RFPhaseImmediateComparisonPolicy.policy NutProof.RFPhaseMixedMULComparisonTrace.RFPhaseMixedMULComparisonTrace.allowed.
(* Concrete instruction-domain extension. Its residual instruction/FU cuts
   are intermediate proof obligations, not a minimal final environment. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(NutProof.RFPhaseImmediateComparisonPolicy.RFPhaseImmediateComparisonPolicy.active_handler choices NutProof.RFPhaseMixedMULComparisonTrace.RFPhaseMixedMULComparisonTrace.allowed(NutProof.RFPhaseMixedMULComparisonTrace.RFPhaseMixedMULComparisonTrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMULComparisonTrace.RFPhaseMixedMULComparisonTrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(NutProof.RFPhaseImmediateComparisonPolicy.RFPhaseImmediateComparisonPolicy.legacy_history_included choices NutProof.RFPhaseMixedMULComparisonTrace.RFPhaseMixedMULComparisonTrace.allowed k states tokens stores events History). Qed.
End RFPhaseMixedMULComparisonImmediateTrace.
