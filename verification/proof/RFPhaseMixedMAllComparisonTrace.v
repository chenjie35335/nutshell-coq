From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMULComparisonImmediateTrace RFPhaseMixedMULComparisonDivisionTrace RFPhaseREMWPolicy RFPhaseDIVWPolicy RFPhaseDIVPolicy.
Module RFPhaseMixedMAllComparisonTrace.









Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Extend the already supported mixed history, without fixing an instruction
   for the whole run. MUL5, all four comparisons, the previous five divide/
   remainder branches and every older legacy event are preserved.
   All thirteen M operations occur in this intermediate mixed domain. The
   selected instruction/FU conditions and signed-DIV exact reference-pair
   compatibility condition are retained; this is not a minimal final assume. *)
Definition with_remw:=NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.policy NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.allowed.
Definition with_divw:=NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.policy with_remw.
Definition allowed:=NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.policy with_divw.
Definition added_event(before after:Store.t):Prop:=
 NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.rem_event before after \/NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.divw_event before after \/NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.div_event before after.
Definition division_event(before after:Store.t):Prop:=
 NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.division_event before after \/added_event before after.
Theorem allowed_cases k before after:
 allowed k before after <->NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.allowed k before after \/added_event before after.
Proof.
 unfold allowed,with_divw,with_remw,NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.policy,NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.policy,NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.policy,added_event. tauto.
Qed.
Theorem all_division_cases k before after:
 allowed k before after <->NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed k before after \/division_event before after.
Proof.
 rewrite allowed_cases NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.allowed_cases. unfold division_event. tauto.
Qed.
Theorem old_step_included k before after:
 NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.allowed k before after ->allowed k before after.
Proof. move=>OldStep. apply(proj2(allowed_cases k before after)). left;exact OldStep. Qed.
Theorem prior_legacy_step_included k before after:
 NutProof.RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.allowed k before after ->allowed k before after.
Proof. move=>OldStep. exact(old_step_included k before after(NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.old_step_included k before after OldStep)). Qed.
Theorem added_step_included k before after:
 added_event before after ->allowed k before after.
Proof. move=>NewStep. apply(proj2(allowed_cases k before after)). right;exact NewStep. Qed.
Theorem active_handler choices:NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices allowed.
Proof.
 apply(NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.active_handler choices with_divw).
 apply(NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.active_handler choices with_remw).
 exact(NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.active_handler choices NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.allowed(NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.active_handler choices)).
Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.allowed History ->NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported allowed History.
Proof.
 move=>Support.
 have S1:=NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.legacy_history_included choices NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.allowed k states tokens stores events History Support.
 have S2:=NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.legacy_history_included choices with_remw k states tokens stores events History S1.
 exact(NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.legacy_history_included choices with_divw k states tokens stores events History S2).
Qed.
Theorem legacy_run_included choices initial whole:
 NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.allowed ->NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial whole allowed.
Proof.
 move=>Support.
 have S1:=NutProof.RFPhaseREMWPolicy.RFPhaseREMWPolicy.legacy_run_included choices initial whole NutProof.RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.allowed Support.
 have S2:=NutProof.RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.legacy_run_included choices initial whole with_remw S1.
 exact(NutProof.RFPhaseDIVPolicy.RFPhaseDIVPolicy.legacy_run_included choices initial whole with_divw S2).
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
End RFPhaseMixedMAllComparisonTrace.
