From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import EXIssueSurvivalLowerBound.
From NutProof Require ReferenceRFEventReads EXIssueReferenceLedgerPrefix.
Module EXIssueSurvivingLedger.
Import EXIssueSurvivalLowerBound.EXIssueSurvivalLowerBound.
Lemma present_ex_lower k last tokens owner :
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens ->
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens -> lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens).
Proof.
 intros [_[_[_[_[_[_[_[CW[CE WE]]]]]]]]] [EX|[WB|Checker]].
 - rewrite EX. cbn[lower]. lia.
 - rewrite WB in WE. destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens);cbn[lower EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes]in *;[lia|exact I].
 - rewrite Checker in CE. destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens);cbn[lower EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes]in *;[lia|exact I].
Qed.
Theorem surviving_lower choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) :
 forall owner,EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens ->
 lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens) /\
 (Nat.lt owner.+1 k ->lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens)) /\
 (Nat.lt owner.+2 k ->lower owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)).
Proof.
 induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin v0 v1 History IH Evaluate].
 - intros owner [EX|[WB|Checker]];discriminate.
 - intros owner Present.
   have NewHistory:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 t origin v0 v1 History Evaluate.
   have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k.+1 s1 _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k.+1 s1 _ _ NewHistory).
   split;first exact(present_ex_lower _ _ _ _ Order Present).
   destruct(Nat.eq_dec owner k)as[Same|Different].
   + subst owner. split;intro Bad;exfalso;lia.
   + have [_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ v0.
     have [Past Clear]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.past_present k _ t owner Reset Different Present.
     have [EX [WB Checker]]:=IH owner Past.
     have [previous Order0]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 t (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 t origin History).
     have Bound:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.present_bound k previous t owner Order0 Past.
     split.
     * intro Age. have Le:Nat.le owner k by lia. have [_ Result]:=advance_partial_lower owner k (ActualRegisterLane.ActualRegisterLane.lane_store v0) t Le EX. exact Result.
     * intro Age. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token].
       destruct(is_zero(Store.acc(7922%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0)));[apply WB;lia|exact I].
Qed.
Theorem late_surviving_lower choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner :
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens -> Nat.lt owner.+2 k -> all_lower owner tokens.
Proof. intros Present Age. have [EX[WB Checker]]:=surviving_lower choices k states tokens stores History owner Present. repeat split;[exact EX|apply WB;lia|apply Checker;exact Age]. Qed.
Print Assumptions late_surviving_lower.

Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma ledger_cycles_bounded choices k states tokens stores events :
 ledger_history choices k states tokens stores events ->
 forall e,List.In e events ->Nat.lt(event_cycle e)k.
Proof.
 intro History. induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - intros e Bad;contradiction.
 - intros e [Same|Member].
   + subst e;cbn;lia.
   + have Bound:=IH e Member. lia.
Qed.
Theorem surviving_late_events_empty choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) :
 forall owner,EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens ->
 forall e,List.In e events ->Nat.lt owner.+2(event_cycle e) ->
 event_owner e=None /\ is_zero(Store.acc(1297%num)(event_store e))=true.
Proof.
 induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - intros owner [EX|[WB|Checker]];discriminate.
 - intros owner Present e Member Age.
   have Before:Nat.lt owner k.
   { have Bound:Nat.lt(event_cycle e)k.+1.
     { destruct Member as[Same|InOld].
       - subst e;cbn;lia.
       - have Old:=ledger_cycles_bounded choices k s0 t origin events History e InOld. lia. }
     lia. }
   have Different:owner<>k by lia.
   have [_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ v0.
   have [Past Clear]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.past_present k _ t owner Reset Different Present.
   destruct Member as[Same|InOld];last exact(IH owner Past e InOld Age).
   subst e;cbn in Age|-*.
   split;last exact Clear.
   have H:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 t origin events History.
   have Lower:=late_surviving_lower choices k s0 t origin H owner Past Age.
   have Pending:=pending_before owner k (ActualRegisterLane.ActualRegisterLane.lane_store v0) t Different Present.
   have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 t (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 t origin H).
   exact(checker_empty_when_pending owner k last t Order Lower Pending).
Qed.
Print Assumptions surviving_late_events_empty.


Theorem same_issue_surviving_ledger choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) :
 exists state events,
 LoCircuit.LoCircuit.state_at[::]states=Some state /\
 ledger_history choices k states tokens stores events /\
 List.Forall(physical_event choices)events /\
 List.Forall(recorded_event k stores)events /\
 (forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.current_values state)=
 replay(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))events) /\
 (forall owner issue_store,stores owner=Some issue_store -> EXIssueReferenceLedgerPrefix.EXIssueReferenceLedgerPrefix.issue_prefix choices stores events owner issue_store) /\
 forall owner,EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens ->
 forall e,List.In e events ->Nat.lt owner.+2(event_cycle e) ->
 event_owner e=None /\ is_zero(Store.acc(1297%num)(event_store e))=true.
Proof.
 have [state[events[Root[Ledger[Physical[Recorded[Replay Prefix]]]]]]]:=EXIssueReferenceLedgerPrefix.EXIssueReferenceLedgerPrefix.same_issue_ledger_prefixes choices k states tokens stores History.
 exists state,events. split;first exact Root. split;first exact Ledger. split;first exact Physical. split;first exact Recorded. split;first exact Replay. split;first exact Prefix.
 exact(surviving_late_events_empty choices k states tokens stores events Ledger).
Qed.
Print Assumptions same_issue_surviving_ledger.

End EXIssueSurvivingLedger.
