From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import RFIssuePendingLedger.
Module RFIssuePendingReplay.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem same_issue_pending_replay choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists state events issue_store older inputs past_states past_tokens past_stores newer earlier second first
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs past_states),
 LoCircuit.LoCircuit.state_at[::]states=Some state /\
 ledger_history choices k states tokens stores events /\
 stores owner=Some issue_store /\
 ledger_history choices owner past_states past_tokens past_stores earlier /\
 issue_store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 events=newer++second::first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier /\
 event_cycle first=owner.+1 /\event_cycle second=owner.+2 /\
 event_owner first=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token past_tokens /\
 event_owner second=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token past_tokens /\
 (forall id,Nat.lt id owner ->stores id=past_stores id) /\
 List.Forall(fun e=>event_owner e=None /\is_zero(Store.acc(1297%num)(event_store e))=true)newer /\
 physical_event choices first /\ physical_event choices second /\
 recorded_event k stores first /\recorded_event k stores second /\
 (forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.current_values state)=
 replay(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))events).
Proof.
 intro Slot.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [state[events[Root[Ledger[Physical[Recorded Replay]]]]]]:=same_issue_reference_ledger choices k states tokens stores History.
 have [older[inputs[past_states[past_tokens[past_stores[newer[earlier[second[first[view[Past[Same[Events[C1[C2[S1[S2[Preserve Empty]]]]]]]]]]]]]]]]]]:=RFIssuePendingLedger.RFIssuePendingLedger.checker_pending_window choices k states tokens stores events Ledger owner issue_store Slot At.
 have M1:List.In first events by rewrite Events;apply List.in_or_app;right;right;left;reflexivity.
 have M2:List.In second events by rewrite Events;apply List.in_or_app;right;left;reflexivity.
 exists state,events,issue_store,older,inputs,past_states,past_tokens,past_stores,newer,earlier,second,first,view.
 split;first exact Root. split;first exact Ledger. split;first exact At. split;first exact Past. split;first exact Same. split;first exact Events. split;first exact C1. split;first exact C2. split;first exact S1. split;first exact S2. split;first exact Preserve. split;first exact Empty.
 split;first exact(proj1(List.Forall_forall _ _) Physical first M1).
 split;first exact(proj1(List.Forall_forall _ _) Physical second M2).
 split;first exact(proj1(List.Forall_forall _ _) Recorded first M1).
 split;first exact(proj1(List.Forall_forall _ _) Recorded second M2).
 exact Replay.
Qed.
Print Assumptions same_issue_pending_replay.

End RFIssuePendingReplay.
