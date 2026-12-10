From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTSelectedEXForwardValue RFReferenceLedgerEdges ReferenceRFLedgerValues.
Module RFIssueSelectedForwardLedger.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem window_ex_forward choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events)
 owner issue_store past_tokens newer earlier second first right :
 EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner tokens ->
 events=newer++second::first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier ->
 Store.acc(DUTSelectedEXForwardFU.DUTSelectedEXForwardFU.ex_flag right)issue_store=[::true] ->
 Store.acc(8025%num)(event_store first)=Store.acc(8017%num)issue_store.
Proof.
 intros Present Events Selected.
 have Adjacent:events=(newer++[::second])++first::LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier by rewrite -catA;exact Events.
 have Edge:=RFReferenceLedgerEdges.RFReferenceLedgerEdges.adjacent_views choices k states tokens stores events History(newer++[::second])first _ earlier Adjacent.
 destruct Edge as[cycle Edge]. destruct Edge as[older Edge]. destruct Edge as[inputs0 Edge]. destruct Edge as[states0 Edge]. destruct Edge as[inputs1 Edge]. destruct Edge as[states1 Edge]. destruct Edge as[tokens0 Edge]. destruct Edge as[stores0 Edge]. destruct Edge as[before Edge]. destruct Edge as[after Edge].
 destruct Edge as[Cycle0[Cycle1[Store0[Store1[Past[EarlierTokens After]]]]]].
 cbn[event_cycle]in Cycle0. subst cycle. cbn[event_store]in Store0.
 have Prefix:events=(newer++[::second;first])++LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token past_tokens)::earlier by rewrite -catA;exact Events.
 have Fresh:=RFReferenceTokenLedger.RFReferenceTokenLedger.surviving_event_suffix choices k states tokens stores events History owner Present(newer++[::second;first]) _ earlier Prefix(Nat.le_refl owner).
 cbn[event_cycle event_store]in Fresh. rewrite -EarlierTokens Store0 in Fresh.
 rewrite Store0 in Selected.
 have Origin:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices owner states0 tokens0 stores0 earlier Past.
 have [writer[Bound[OldSlot[NextSlot Data]]]]:=DUTSelectedEXForwardValue.DUTSelectedEXForwardValue.selected_surviving_forward choices owner states0 tokens0 stores0 older inputs0 inputs1 states1 before after Origin right Fresh Selected.
 rewrite Store1 Store0. exact Data.
Qed.
Print Assumptions window_ex_forward.
End RFIssueSelectedForwardLedger.
