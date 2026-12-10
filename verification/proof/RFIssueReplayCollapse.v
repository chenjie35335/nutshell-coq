From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import RFIssuePendingReplay.
From NutProof Require ActualReferenceReset.
Module RFIssueReplayCollapse.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Lemma rows_fixed config store old rows :
 low 64(ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.apply_rows config store old rows)=ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.apply_rows config store old rows.
Proof.
 induction rows as[|row rest IH].
 - cbn[ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.apply_rows]. exact(low_low _ (leqnn 64)).
 - cbn[ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.apply_rows]. destruct(ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.row_active config store row);[exact(low_low _ (leqnn 64))|exact IH].
Qed.
Lemma zero_fixed : low 64(from_nat 64 0)=from_nat 64 0.
Proof. rewrite -{1}(size_from_nat 64 0). exact(low_size _). Qed.
Lemma event_fixed index e old : low 64(apply_event index e old)=apply_event index e old.
Proof.
 unfold apply_event,owned_transition. destruct(is_zero(Store.acc(8902%num)(event_store e)));last exact zero_fixed.
 destruct(event_owner e);[apply rows_fixed|exact(low_low _ (leqnn 64))].
Qed.
Lemma replay_fixed index events : low 64(replay index events)=replay index events.
Proof. destruct events as[|e rest];[exact zero_fixed|exact(event_fixed index e (replay index rest))]. Qed.
Lemma empty_prefix_replay index newer earlier :
 List.Forall(fun e=>event_owner e=None /\is_zero(Store.acc(8902%num)(event_store e))=true)newer ->
 replay index(newer++earlier)=replay index earlier.
Proof.
 intro Empty. induction Empty as[|e rest[Slot Clear]Empty IH];first reflexivity.
 change(apply_event index e(replay index(rest++earlier))=replay index earlier).
 rewrite IH. unfold apply_event,owned_transition. rewrite Clear Slot. exact(replay_fixed index earlier).
Qed.
Print Assumptions empty_prefix_replay.

Lemma actual_empty_prefix_replay choices k states tokens stores events newer earlier index
 (History:ledger_history choices k states tokens stores events) :
 events=newer++earlier ->
 List.Forall(fun e=>event_owner e=None /\is_zero(Store.acc(1297%num)(event_store e))=true)newer ->
 replay index events=replay index earlier.
Proof.
 intros Events Empty. rewrite Events. apply empty_prefix_replay.
 apply List.Forall_forall. intros e Member.
 have [Slot Clear]:=proj1(List.Forall_forall _ _) Empty e Member.
 split;first exact Slot.
 have InEvents:List.In e events by rewrite Events;apply List.in_or_app;left;exact Member.
 have Prefixes:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_event_prefixes choices k states tokens stores events History.
 have [previous[inputs[past_states[past_tokens[past_stores[Past[view[Same[Owner[Before Preserve]]]]]]]]]]:=proj1(List.Forall_forall _ _) Prefixes e InEvents.
 rewrite Same ActualReferenceReset.ActualReferenceReset.reference_reset_equal. rewrite Same in Clear. exact Clear.
Qed.
Theorem same_issue_two_pending_effects choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists state issue_store older inputs past_states past_tokens past_stores earlier second first
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs past_states),
 LoCircuit.LoCircuit.state_at[::]states=Some state /\
 stores owner=Some issue_store /\
 ledger_history choices owner past_states past_tokens past_stores earlier /\
 issue_store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 event_cycle first=owner.+1 /\event_cycle second=owner.+2 /\
 event_owner first=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token past_tokens /\
 event_owner second=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token past_tokens /\
 (forall id,Nat.lt id owner ->stores id=past_stores id) /\
 physical_event choices first /\physical_event choices second /\
 recorded_event k stores first /\recorded_event k stores second /\
 (forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 let index:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)in
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.current_values state)=
 apply_event index second(apply_event index first(apply_event index(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens))(replay index earlier)))).
Proof.
 intro Slot.
 have Result:=RFIssuePendingReplay.RFIssuePendingReplay.same_issue_pending_replay choices k states tokens stores History owner Slot.
 destruct Result as[state Result].
 destruct Result as[events Result].
 destruct Result as[issue_store Result].
 destruct Result as[older Result].
 destruct Result as[inputs Result].
 destruct Result as[past_states Result].
 destruct Result as[past_tokens Result].
 destruct Result as[past_stores Result].
 destruct Result as[newer Result].
 destruct Result as[earlier Result].
 destruct Result as[second Result].
 destruct Result as[first Result].
 destruct Result as[view Result].
 destruct Result as[Root Result].
 destruct Result as[Ledger Result].
 destruct Result as[At Result].
 destruct Result as[Past Result].
 destruct Result as[Same Result].
 destruct Result as[Events Result].
 destruct Result as[C1 Result].
 destruct Result as[C2 Result].
 destruct Result as[S1 Result].
 destruct Result as[S2 Result].
 destruct Result as[Preserve Result].
 destruct Result as[Empty Result].
 destruct Result as[P1 Result].
 destruct Result as[P2 Result].
 destruct Result as[R1 Result].
 destruct Result as[R2 Result].
 rename Result into Replay.
 exists state,issue_store,older,inputs,past_states,past_tokens,past_stores,earlier,second,first,view.
 split;first exact Root. split;first exact At. split;first exact Past. split;first exact Same. split;first exact C1. split;first exact C2. split;first exact S1. split;first exact S2. split;first exact Preserve. split;first exact P1. split;first exact P2. split;first exact R1. split;first exact R2.
 intros d Member index. rewrite(Replay d Member).
 have Collapse:=actual_empty_prefix_replay choices k states tokens stores events newer _ index Ledger Events Empty.
 exact Collapse.
Qed.
Print Assumptions same_issue_two_pending_effects.

End RFIssueReplayCollapse.
