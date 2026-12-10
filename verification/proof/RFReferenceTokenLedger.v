From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import EXIssueSurvivingLedger.
Module RFReferenceTokenLedger.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition replay_tokens events := foldr(fun e tokens=>EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(event_cycle e)(event_store e)tokens) EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens events.
Lemma ledger_tokens choices k states tokens stores events :
 ledger_history choices k states tokens stores events -> tokens=replay_tokens events.
Proof.
 intro History. induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - reflexivity.
 - change (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k (ActualRegisterLane.ActualRegisterLane.lane_store v0) t = EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k (ActualRegisterLane.ActualRegisterLane.lane_store v0) (replay_tokens events)). rewrite IH. reflexivity.
Qed.
Definition token_ledger events := forall newer e earlier,
 events=newer++e::earlier ->event_owner e=EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(replay_tokens earlier).
Lemma token_ledger_cons e events : token_ledger events ->event_owner e=EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(replay_tokens events) ->token_ledger(e::events).
Proof.
 intros History Slot newer event earlier Equal. destruct newer as[|head rest].
 - cbn[cat]in Equal. injection Equal as Same Tail. subst event earlier. exact Slot.
 - cbn[cat]in Equal. injection Equal as Same Tail. exact(History rest event earlier Tail).
Qed.
Theorem actual_token_ledger choices k states tokens stores events :
 ledger_history choices k states tokens stores events ->token_ledger events.
Proof.
 intro History. induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - intros newer e earlier Bad. destruct newer;discriminate.
 - apply token_ledger_cons;first exact IH.
   cbn[event_owner]. rewrite <-(ledger_tokens choices k s0 t origin events History). reflexivity.
Qed.
Theorem surviving_events_reset_clear choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) :
 forall owner,EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens ->
 forall e,List.In e events ->Nat.lt owner(event_cycle e) ->is_zero(Store.acc(1297%num)(event_store e))=true.
Proof.
 induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - intros owner [EX|[WB|Checker]];discriminate.
 - intros owner Present e Member Age.
   have Before:Nat.lt owner k.
   { destruct Member as[Same|InOld].
     - subst e;exact Age.
     - have Old:=EXIssueSurvivingLedger.EXIssueSurvivingLedger.ledger_cycles_bounded choices k s0 t origin events History e InOld. lia. }
   have Different:owner<>k by lia.
   have [_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ v0.
   have [Past Clear]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.past_present k _ t owner Reset Different Present.
   destruct Member as[Same|InOld];last exact(IH owner Past e InOld Age).
   subst e;exact Clear.
Qed.
Print Assumptions actual_token_ledger.
Print Assumptions surviving_events_reset_clear.

Lemma ledger_position_cycle choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) :
 forall newer e earlier,events=newer++e::earlier ->k=Nat.add (Nat.add (event_cycle e) (size newer)) 1.
Proof.
 induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - intros newer e earlier Bad. destruct newer;discriminate.
 - intros newer e earlier Equal. destruct newer as[|head rest].
   + cbn[cat]in Equal. injection Equal as Same Tail. subst e. cbn[event_cycle size]. lia.
   + cbn[cat]in Equal. injection Equal as Same Tail. have Bound:=IH rest e earlier Tail. cbn[size]. lia.
Qed.
Theorem surviving_event_suffix choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) :
 forall owner,EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens ->
 forall newer e earlier,events=newer++e::earlier ->Nat.le owner(event_cycle e) ->
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(event_cycle e)(event_store e)(replay_tokens earlier)).
Proof.
 induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - intros owner [EX|[WB|Checker]];discriminate.
 - intros owner Present newer e earlier Equal Age. destruct newer as[|head rest].
   + cbn[cat]in Equal. injection Equal as Same Tail. subst e earlier.
     cbn[event_cycle event_store]. rewrite <-(ledger_tokens choices k s0 t origin events History). exact Present.
   + cbn[cat]in Equal. injection Equal as Same Tail.
     have Position:=ledger_position_cycle choices k s0 t origin events History rest e earlier Tail.
     have Different:owner<>k by lia.
     have [_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ v0.
     have [Past Clear]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.past_present k _ t owner Reset Different Present.
     exact(IH owner Past rest e earlier Tail Age).
Qed.
Print Assumptions surviving_event_suffix.

End RFReferenceTokenLedger.
