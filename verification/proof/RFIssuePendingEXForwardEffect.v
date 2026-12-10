From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTSelectedEXForwardValue RFReferenceLedgerEdges ReferenceRFLedgerValues.
From NutProof Require DUTSelectedEXForwardEffect RFIssuePendingForwardValues RFIssueSurvivingFaultExclusion.
Module RFIssuePendingEXForwardEffect.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem window_ex_forward choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events)
 owner issue_store past_tokens newer earlier second first right :
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens ->
 events=newer++second::first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier ->
 Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue_store=[::true] ->
 Store.acc 8025%num(event_store first)=Store.acc 8017%num issue_store /\
 Store.acc 8027%num(event_store first)=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)issue_store /\
 Store.acc 8029%num(event_store first)=[::true].
Proof.
 intros Present Events Selected.
 have NoFault:=RFIssueSurvivingFaultExclusion.RFIssueSurvivingFaultExclusion.window_selected_ex_no_fault choices k states tokens stores events History owner issue_store past_tokens newer earlier second first right Present Events Selected.
 have Adjacent:events=(newer++[::second])++first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier by rewrite -catA;exact Events.
 have Edge:=RFReferenceLedgerEdges.RFReferenceLedgerEdges.adjacent_views choices k states tokens stores events History(newer++[::second])first _ earlier Adjacent.
 destruct Edge as[cycle Edge]. destruct Edge as[older Edge]. destruct Edge as[inputs0 Edge]. destruct Edge as[states0 Edge]. destruct Edge as[inputs1 Edge]. destruct Edge as[states1 Edge]. destruct Edge as[tokens0 Edge]. destruct Edge as[stores0 Edge]. destruct Edge as[before Edge]. destruct Edge as[after Edge].
 destruct Edge as[Cycle0[Cycle1[Store0[Store1[Past[EarlierTokens After]]]]]].
 cbn[event_cycle]in Cycle0. subst cycle. cbn[event_store]in Store0.
 have Prefix:events=(newer++[::second;first])++LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier by rewrite -catA;exact Events.
 have Fresh:=RFReferenceTokenLedger.RFReferenceTokenLedger.surviving_event_suffix choices k states tokens stores events History owner Present(newer++[::second;first]) _ earlier Prefix(Nat.le_refl owner).
 cbn[event_cycle event_store]in Fresh. rewrite -EarlierTokens Store0 in Fresh.
 rewrite Store0 in Selected,NoFault.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices owner states0 tokens0 stores0 earlier Past.
 have [writer[Bound[OldSlot[NextSlot Data]]]]:=DUTSelectedEXForwardEffect.DUTSelectedEXForwardEffect.selected_surviving_ex_effect choices owner states0 tokens0 stores0 older inputs0 inputs1 states1 before after Origin right Fresh Selected NoFault.
 rewrite Store1 Store0. exact Data.
Qed.
Theorem same_issue_pending_ex_effect choices k states tokens stores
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
 apply_event index second(apply_event index first(Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) /\
 (forall right,Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue_store=[::true] ->
 Store.acc 8025%num(event_store first)=Store.acc 8017%num issue_store /\
 Store.acc 8027%num(event_store first)=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)issue_store /\
 Store.acc 8029%num(event_store first)=[::true]).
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
 split;first exact Root. split;first exact At. split;first exact Past. split;first exact Same. split;first exact C1. split;first exact C2. split;first exact S1. split;first exact S2. split;first exact Preserve. split;first exact P1. split;first exact P2. split;first exact R1. split;first exact R2. split.
 - intros d Member index. rewrite(Replay d Member).
   have Collapse:=RFIssueReplayCollapse.RFIssueReplayCollapse.actual_empty_prefix_replay choices k states tokens stores events newer _ index Ledger Events Empty.
   rewrite Collapse.
   have Next:=ReferenceRFLedgerValues.ReferenceRFLedgerValues.ledger_next_values choices owner past_states past_tokens past_stores earlier Past older inputs view d Member.
   rewrite -Same in Next. rewrite Next. reflexivity.
 - intros right Selected.
   have Present:EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens by right;right;exact Slot.
   exact(window_ex_forward choices k states tokens stores events Ledger owner issue_store past_tokens newer earlier second first right Present Events Selected).
Qed.
Print Assumptions same_issue_pending_ex_effect.
End RFIssuePendingEXForwardEffect.
