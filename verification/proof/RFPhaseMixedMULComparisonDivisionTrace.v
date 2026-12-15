From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMULComparisonImmediateTrace RFPhaseDIVUPolicy RFPhaseREMUPolicy RFPhaseDIVUWPolicy RFPhaseREMUWPolicy RFPhaseREMPolicy.
Module RFPhaseMixedMULComparisonDivisionTrace.










Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Every reached edge can independently choose any old or new branch.
   This permits arbitrary interleaving; no single instruction is fixed for a run.
   Residual actual instruction/FU selection is intermediate support evidence,
   not a claimed minimal final environment for the original GPR assertions. *)
Definition with_divu:=NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.policy NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed.
Definition with_remu:=NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.policy with_divu.
Definition with_divuw:=NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.policy with_remu.
Definition with_remuw:=NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.policy with_divuw.
Definition allowed:=NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.policy with_remuw.
Definition division_event(before after:Store.t):Prop:=
 NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.divu_event before after \/NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.remu_event before after \/
 NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.remu_event before after \/NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.remu_event before after \/NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.rem_event before after.
Theorem allowed_cases k before after:
 allowed k before after <->NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed k before after \/division_event before after.
Proof.
 unfold allowed,with_remuw,with_divuw,with_remu,with_divu,
 NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.policy,NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.policy,NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.policy,NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.policy,NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.policy,division_event. tauto.
Qed.
Theorem old_step_included k before after:
 NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed k before after ->allowed k before after.
Proof. move=>Old. apply(proj2(allowed_cases k before after)). left;exact Old. Qed.
Theorem division_step_included k before after:
 division_event before after ->allowed k before after.
Proof. move=>New. apply(proj2(allowed_cases k before after)). right;exact New. Qed.
Theorem active_handler choices:NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof.
 apply(NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.active_handler choices with_remuw).
 apply(NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.active_handler choices with_divuw).
 apply(NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.active_handler choices with_remu).
 apply(NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.active_handler choices with_divu).
 exact(NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.active_handler choices NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed(NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.active_handler choices)).
Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed History ->NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof.
 move=>Support.
 have S1:=NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.legacy_history_included choices NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed k states tokens stores events History Support.
 have S2:=NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.legacy_history_included choices with_divu k states tokens stores events History S1.
 have S3:=NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.legacy_history_included choices with_remu k states tokens stores events History S2.
 have S4:=NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.legacy_history_included choices with_divuw k states tokens stores events History S3.
 exact(NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.legacy_history_included choices with_remuw k states tokens stores events History S4).
Qed.
Theorem legacy_run_included choices initial whole:
 NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed ->NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof.
 move=>Support.
 have S1:=NutProof.RFPhaseDIVUPolicy.RFPhaseDIVUPolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed Support.
 have S2:=NutProof.RFPhaseREMUPolicy.RFPhaseREMUPolicy.legacy_run_included choices initial whole with_divu S1.
 have S3:=NutProof.RFPhaseDIVUWPolicy.RFPhaseDIVUWPolicy.legacy_run_included choices initial whole with_remu S2.
 have S4:=NutProof.RFPhaseREMUWPolicy.RFPhaseREMUWPolicy.legacy_run_included choices initial whole with_divuw S3.
 exact(NutProof.RFPhaseREMPolicy.RFPhaseREMPolicy.legacy_run_included choices initial whole with_remuw S4).
Qed.
Theorem ledger_phase_relation choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History ->
 forall older inputs(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states),
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Proof. exact(NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.ledger_phase_relation choices allowed(active_handler choices)k states tokens stores events History). Qed.
Print Assumptions active_handler.
Print Assumptions legacy_history_included.
Print Assumptions ledger_phase_relation.
End RFPhaseMixedMULComparisonDivisionTrace.
