From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMULComparisonImmediateTrace RFPhaseDIVUPolicy RFPhaseREMUPolicy RFPhaseDIVUWPolicy RFPhaseREMUWPolicy RFPhaseREMPolicy.
Module RFPhaseMixedMULComparisonDivisionTrace.
Module Legacy:=RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.
Module DU:=RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.
Module RU:=RFPhaseREMUPolicy.RFPhaseREMUPolicy.
Module DW:=RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.
Module RW:=RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.
Module SR:=RFPhaseREMPolicy.RFPhaseREMPolicy.
Module R:=RFPhaseTraceInduction.RFPhaseTraceInduction.
Module Run:=RFPhaseSupportedRun.RFPhaseSupportedRun.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Every reached edge can independently choose any old or new branch.
   This permits arbitrary interleaving; no single instruction is fixed for a run.
   Residual actual instruction/FU selection is intermediate support evidence,
   not a claimed minimal final environment for the original GPR assertions. *)
Definition with_divu:=DU.policy Legacy.allowed.
Definition with_remu:=RU.policy with_divu.
Definition with_divuw:=DW.policy with_remu.
Definition with_remuw:=RW.policy with_divuw.
Definition allowed:=SR.policy with_remuw.
Definition division_event(before after:Store.t):Prop:=
 DU.divu_event before after \/RU.remu_event before after \/
 DW.remu_event before after \/RW.remu_event before after \/SR.rem_event before after.
Theorem allowed_cases k before after:
 allowed k before after <->Legacy.allowed k before after \/division_event before after.
Proof.
 unfold allowed,with_remuw,with_divuw,with_remu,with_divu,
 SR.policy,RW.policy,DW.policy,RU.policy,DU.policy,division_event. tauto.
Qed.
Theorem old_step_included k before after:
 Legacy.allowed k before after ->allowed k before after.
Proof. move=>Old. apply(proj2(allowed_cases k before after)). left;exact Old. Qed.
Theorem division_step_included k before after:
 division_event before after ->allowed k before after.
Proof. move=>New. apply(proj2(allowed_cases k before after)). right;exact New. Qed.
Theorem active_handler choices:R.active_step_handler choices allowed.
Proof.
 apply(SR.active_handler choices with_remuw).
 apply(RW.active_handler choices with_divuw).
 apply(DW.active_handler choices with_remu).
 apply(RU.active_handler choices with_divu).
 exact(DU.active_handler choices Legacy.allowed(Legacy.active_handler choices)).
Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 R.supported Legacy.allowed History ->R.supported allowed History.
Proof.
 move=>Support.
 have S1:=DU.legacy_history_included choices Legacy.allowed k states tokens stores events History Support.
 have S2:=RU.legacy_history_included choices with_divu k states tokens stores events History S1.
 have S3:=DW.legacy_history_included choices with_remu k states tokens stores events History S2.
 have S4:=RW.legacy_history_included choices with_divuw k states tokens stores events History S3.
 exact(SR.legacy_history_included choices with_remuw k states tokens stores events History S4).
Qed.
Theorem legacy_run_included choices initial whole:
 Run.run_support choices initial whole Legacy.allowed ->Run.run_support choices initial whole allowed.
Proof.
 move=>Support.
 have S1:=DU.legacy_run_included choices initial whole Legacy.allowed Support.
 have S2:=RU.legacy_run_included choices initial whole with_divu S1.
 have S3:=DW.legacy_run_included choices initial whole with_remu S2.
 have S4:=RW.legacy_run_included choices initial whole with_divuw S3.
 exact(SR.legacy_run_included choices initial whole with_remuw S4).
Qed.
Theorem ledger_phase_relation choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 R.supported allowed History ->
 forall older inputs(view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 is_zero(Store.acc 1297%num(L.lane_store view))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state view).
Proof. exact(R.ledger_phase_relation choices allowed(active_handler choices)k states tokens stores events History). Qed.
Print Assumptions active_handler.
Print Assumptions legacy_history_included.
Print Assumptions ledger_phase_relation.
End RFPhaseMixedMULComparisonDivisionTrace.
