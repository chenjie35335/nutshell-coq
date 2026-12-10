From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import RFReferenceTokenLedger CheckerPastEXOwner.
Module RFIssuePendingLedger.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Import RFReferenceTokenLedger.RFReferenceTokenLedger.
Lemma split_last_two (events:seq ledger_event) : Nat.le 2(size events) ->
 exists newer second first,events=newer++[::second;first].
Proof.
 induction events as[|a rest IH];first(cbn[size];lia).
 destruct rest as[|b tail];first(cbn[size];lia).
 destruct tail as[|c tail].
 - intro Bound. exists[::],a,b. reflexivity.
 - intro Bound. have Enough:Nat.le 2(size(b::c::tail)) by cbn[size];lia.
   have [newer[second[first Equal]]]:=IH Enough.
   exists(a::newer),second,first. cbn[cat]. rewrite Equal. reflexivity.
Qed.
Lemma checker_age choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->Nat.lt owner.+2 k.
Proof.
 intro Slot. have [cycle[older[inputs[past_states[past_tokens[past_stores[view[Time[Past[EX Preserve]]]]]]]]]]:=CheckerPastEXOwner.CheckerPastEXOwner.checker_past_ex choices k states tokens stores History owner Slot.
 have [last[_[Bound Rest]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices cycle past_states past_tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices cycle past_states past_tokens past_stores Past).
 rewrite EX in Bound. cbn[EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded]in Bound. lia.
Qed.
Lemma captured_slot_progress choices owner states tokens stores older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs states)
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices owner states tokens stores) :
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens.
Proof.
 intro Present.
 have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices owner states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices owner states tokens stores History).
 have [R[F[Capture EX]]]:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.fresh_present owner _ tokens last Order Present.
 have [_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ view.
 split.
 - cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]. rewrite Reset R. reflexivity.
 - have [_ Flush]:=PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal choices _ _ _ _ view.
   have [Valid _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices owner states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices owner states tokens stores History) _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)=>[old_owner|].
   + have Live:is_zero(Store.acc(8009%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
     { rewrite Slot in Valid. change(true= ~~is_zero(Store.acc(8009%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Valid.
       destruct(is_zero(Store.acc(8009%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));[discriminate Valid|reflexivity]. }
     have Advance:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices _ _ _ _ view Capture Live.
     cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite R -Flush F Advance Slot. reflexivity.
   + cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite Slot.
     destruct(is_zero(Store.acc(1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))&&is_zero(Store.acc(8320%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))&& ~~is_zero(Store.acc(8256%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.

Print Assumptions captured_slot_progress.
Theorem checker_pending_window choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) owner issue_store :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 stores owner=Some issue_store ->
 exists older inputs past_states past_tokens past_stores newer earlier second first
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs past_states),
 ledger_history choices owner past_states past_tokens past_stores earlier /\
 issue_store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 events=newer++second::first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier /\
 event_cycle first=owner.+1 /\event_cycle second=owner.+2 /\
 event_owner first=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token past_tokens /\
 event_owner second=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token past_tokens /\
 (forall id,Nat.lt id owner ->stores id=past_stores id) /\
 List.Forall(fun e=>event_owner e=None /\is_zero(Store.acc(1297%num)(event_store e))=true)newer.
Proof.
 intros Slot At.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k states tokens stores events History.
 have Age:=checker_age choices k states tokens stores Origin owner Slot.
 have Present:EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens by right;right;exact Slot.
 have [older[inputs[past_states[past_tokens[past_stores[prefix[earlier[view[Past[Same[Capture[Events[Later Preserve]]]]]]]]]]]]]:=EXIssueReferenceLedgerPrefix.EXIssueReferenceLedgerPrefix.ledger_issue_prefixes choices k states tokens stores events History owner issue_store At.
 have Position:=ledger_position_cycle choices k states tokens stores events History prefix _ earlier Events.
 cbn[event_cycle]in Position.
 have Enough:Nat.le 2(size prefix) by lia.
 have [newer[second[first Split]]]:=split_last_two prefix Enough.
 have Full:events=newer++second::first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier.
 { rewrite Events Split -catA. reflexivity. }
 have FirstDecomp:events=(newer++[::second])++first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier.
 { rewrite -catA. exact Full. }
 have P1:=ledger_position_cycle choices k states tokens stores events History(newer++[::second]) first _ FirstDecomp.
 have P2:=ledger_position_cycle choices k states tokens stores events History newer second _ Full.
 have Size1:size(newer++[::second])=(size newer).+1 by change(length(newer++[::second])=S(length newer));rewrite List.app_length;cbn;lia.
 have Size2:size(newer++[::second;first])=(size newer).+2 by change(length(newer++[::second;first])=S(S(length newer)));rewrite List.app_length;cbn;lia.
 rewrite Size1 in P1. rewrite Split Size2 in Position.
 have Cycle1:event_cycle first=owner.+1 by lia.
 have Cycle2:event_cycle second=owner.+2 by lia.
 have Fresh:=surviving_event_suffix choices k states tokens stores events History owner Present prefix _ earlier Events (Nat.le_refl owner).
 cbn[event_cycle event_store]in Fresh.
 have EarlierTokens:=ledger_tokens choices owner past_states past_tokens past_stores earlier Past.
 rewrite -EarlierTokens Same in Fresh.
 have PastOrigin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices owner past_states past_tokens past_stores earlier Past.
 have [NextChecker NextWB]:=captured_slot_progress choices owner past_states past_tokens past_stores older inputs view PastOrigin Fresh.
 have Consistency:=actual_token_ledger choices k states tokens stores events History.
 have FirstSlot:=Consistency(newer++[::second]) first _ FirstDecomp.
 change(event_owner first=EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner issue_store(replay_tokens earlier)))in FirstSlot.
 rewrite -EarlierTokens Same NextChecker in FirstSlot.
 have FirstMember:List.In first events.
 { rewrite Full. apply List.in_or_app;right;right;left;reflexivity. }
 have Clear:=surviving_events_reset_clear choices k states tokens stores events History owner Present first FirstMember (ltac:(rewrite Cycle1;lia)).
 have Prefixes:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_event_prefixes choices k states tokens stores events History.
 have [previous[first_inputs[first_states[first_tokens[first_stores[FirstHistory[first_view[FirstStore[FirstOwner[FirstBefore FirstPreserve]]]]]]]]]]:=proj1(List.Forall_forall _ _) Prefixes first FirstMember.
 have [_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ first_view.
 have CheckerReset:is_zero(Store.acc(7922%num)(event_store first))=true.
 { rewrite FirstStore Reset. rewrite FirstStore in Clear. exact Clear. }
 have SecondSlot:=Consistency newer second _ Full.
 change(event_owner second=EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens(event_cycle first)(event_store first)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner issue_store(replay_tokens earlier))))in SecondSlot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in SecondSlot.
 rewrite CheckerReset in SecondSlot.
 change(event_owner second=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens owner issue_store(replay_tokens earlier)))in SecondSlot.
 rewrite -EarlierTokens Same NextWB in SecondSlot.
 exists older,inputs,past_states,past_tokens,past_stores,newer,earlier,second,first,view.
 split;first exact Past. split;first exact Same. split;first exact Full. split;first exact Cycle1. split;first exact Cycle2. split;first exact FirstSlot. split;first exact SecondSlot. split;first exact Preserve.
 apply List.Forall_forall. intros e InNewer.
 have Member:List.In e events by rewrite Full;apply List.in_or_app;left;exact InNewer.
 have Bound:Nat.lt owner.+2(event_cycle e).
 { have NewLater:=Later. rewrite Split in NewLater.
   (* Strict chronological positions follow from the actual ledger, not just owner ordering. *)
   apply List.in_split in InNewer. destruct InNewer as[before[after Equal]].
   have Decomp:events=before++e::after++second::first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier.
   { rewrite Full Equal -catA. reflexivity. }
   have PE:=ledger_position_cycle choices k states tokens stores events History before e _ Decomp.
   have Size:size newer=Nat.add(size before)(size after).+1.
   { rewrite Equal. change(length(before++e::after)=Nat.add(length before)(S(length after))). rewrite List.app_length. reflexivity. }
   rewrite Size in P2. lia. }
 exact(EXIssueSurvivingLedger.EXIssueSurvivingLedger.surviving_late_events_empty choices k states tokens stores events History owner Present e Member Bound).
Qed.
Print Assumptions checker_pending_window.

End RFIssuePendingLedger.
