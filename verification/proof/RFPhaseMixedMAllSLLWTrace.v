From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMAllWordArithmeticTrace RFPhaseSLLWPolicy.
Module RFPhaseMixedMAllSLLWTrace.


Definition allowed:=NutProof.RFPhaseSLLWPolicy.RFPhaseSLLWPolicy.policy NutProof.RFPhaseMixedMAllWordArithmeticTrace.RFPhaseMixedMAllWordArithmeticTrace.allowed.
(* Concrete instruction-domain extension. Its residual instruction/FU cuts
   are intermediate proof obligations, not a minimal final environment. *)
Theorem active_handler choices:
 RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof. exact(NutProof.RFPhaseSLLWPolicy.RFPhaseSLLWPolicy.active_handler choices NutProof.RFPhaseMixedMAllWordArithmeticTrace.RFPhaseMixedMAllWordArithmeticTrace.allowed(NutProof.RFPhaseMixedMAllWordArithmeticTrace.RFPhaseMixedMAllWordArithmeticTrace.active_handler choices)). Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events):
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMAllWordArithmeticTrace.RFPhaseMixedMAllWordArithmeticTrace.allowed History ->
 RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof. exact(NutProof.RFPhaseSLLWPolicy.RFPhaseSLLWPolicy.legacy_history_included choices NutProof.RFPhaseMixedMAllWordArithmeticTrace.RFPhaseMixedMAllWordArithmeticTrace.allowed k states tokens stores events History). Qed.
Theorem legacy_run_included choices initial whole:
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMAllWordArithmeticTrace.RFPhaseMixedMAllWordArithmeticTrace.allowed ->
 RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof. exact(NutProof.RFPhaseSLLWPolicy.RFPhaseSLLWPolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMAllWordArithmeticTrace.RFPhaseMixedMAllWordArithmeticTrace.allowed). Qed.
End RFPhaseMixedMAllSLLWTrace.
