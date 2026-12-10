From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require RFPhaseMixedMULComparisonImmediateTrace RFPhaseMixedMULComparisonDivisionTrace RFPhaseREMWPolicy RFPhaseDIVWPolicy RFPhaseDIVPolicy.
Module RFPhaseMixedMAllComparisonTrace.
Module Base:=RFPhaseMixedMULComparisonImmediateTrace.RFPhaseMixedMULComparisonImmediateTrace.
Module Old:=RFPhaseMixedMULComparisonDivisionTrace.RFPhaseMixedMULComparisonDivisionTrace.
Module RW:=RFPhaseREMWPolicy.RFPhaseREMWPolicy.
Module DW:=RFPhaseDIVWPolicy.RFPhaseDIVWPolicy.
Module SD:=RFPhaseDIVPolicy.RFPhaseDIVPolicy.
Module R:=RFPhaseTraceInduction.RFPhaseTraceInduction.
Module Run:=RFPhaseSupportedRun.RFPhaseSupportedRun.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
(* Extend the already supported mixed history, without fixing an instruction
   for the whole run. MUL5, all four comparisons, the previous five divide/
   remainder branches and every older legacy event are preserved.
   All thirteen M operations occur in this intermediate mixed domain. The
   selected instruction/FU conditions and signed-DIV exact reference-pair
   compatibility condition are retained; this is not a minimal final assume. *)
Definition with_remw:=RW.policy Old.allowed.
Definition with_divw:=DW.policy with_remw.
Definition allowed:=SD.policy with_divw.
Definition added_event(before after:Store.t):Prop:=
 RW.rem_event before after \/DW.divw_event before after \/SD.div_event before after.
Definition division_event(before after:Store.t):Prop:=
 Old.division_event before after \/added_event before after.
Theorem allowed_cases k before after:
 allowed k before after <->Old.allowed k before after \/added_event before after.
Proof.
 unfold allowed,with_divw,with_remw,SD.policy,DW.policy,RW.policy,added_event. tauto.
Qed.
Theorem all_division_cases k before after:
 allowed k before after <->Base.allowed k before after \/division_event before after.
Proof.
 rewrite allowed_cases Old.allowed_cases. unfold division_event. tauto.
Qed.
Theorem old_step_included k before after:
 Old.allowed k before after ->allowed k before after.
Proof. move=>OldStep. apply(proj2(allowed_cases k before after)). left;exact OldStep. Qed.
Theorem prior_legacy_step_included k before after:
 Base.allowed k before after ->allowed k before after.
Proof. move=>OldStep. exact(old_step_included k before after(Old.old_step_included k before after OldStep)). Qed.
Theorem added_step_included k before after:
 added_event before after ->allowed k before after.
Proof. move=>NewStep. apply(proj2(allowed_cases k before after)). right;exact NewStep. Qed.
Theorem active_handler choices:R.active_step_handler choices allowed.
Proof.
 apply(SD.active_handler choices with_divw).
 apply(DW.active_handler choices with_remw).
 exact(RW.active_handler choices Old.allowed(Old.active_handler choices)).
Qed.
Theorem legacy_history_included choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events):
 R.supported Old.allowed History ->R.supported allowed History.
Proof.
 move=>Support.
 have S1:=RW.legacy_history_included choices Old.allowed k states tokens stores events History Support.
 have S2:=DW.legacy_history_included choices with_remw k states tokens stores events History S1.
 exact(SD.legacy_history_included choices with_divw k states tokens stores events History S2).
Qed.
Theorem legacy_run_included choices initial whole:
 Run.run_support choices initial whole Old.allowed ->Run.run_support choices initial whole allowed.
Proof.
 move=>Support.
 have S1:=RW.legacy_run_included choices initial whole Old.allowed Support.
 have S2:=DW.legacy_run_included choices initial whole with_remw S1.
 exact(SD.legacy_run_included choices initial whole with_divw S2).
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
End RFPhaseMixedMAllComparisonTrace.
