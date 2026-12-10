From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import RFReferenceTokenLedger.
Module RFReferenceLedgerEdges.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem adjacent_views choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) :
 forall newer later earlier_event earlier,
 events=newer++later::earlier_event::earlier ->
 exists cycle older inputs0 states0 inputs1 states1 tokens0 stores0
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older inputs0 states0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states0 inputs1 states1),
 event_cycle earlier_event=cycle /\event_cycle later=cycle.+1 /\
 event_store earlier_event=ActualRegisterLane.ActualRegisterLane.lane_store before /\
 event_store later=ActualRegisterLane.ActualRegisterLane.lane_store after /\
 ledger_history choices cycle states0 tokens0 stores0 earlier /\
 tokens0=RFReferenceTokenLedger.RFReferenceTokenLedger.replay_tokens earlier /\
 ledger_history choices cycle.+1 states1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens0)
 (EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)stores0)
 (earlier_event::earlier).
Proof.
 induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - intros newer later earlier_event earlier Bad. destruct newer;discriminate.
 - intros newer later earlier_event earlier Equal. destruct newer as[|head rest].
   + cbn[cat]in Equal. injection Equal as Same Tail. subst later.
     destruct History as[initial_inputs initial j inputs states view Initialize Evaluate0|j previous a0 t0 a1 t1 slots origins old_events u0 u1 Past Evaluate0];first discriminate Tail.
     injection Tail as SameEarlier EqualEvents. subst earlier_event earlier.
     exists j,previous,a0,t0,a1,t1,slots,origins,u0,u1.
     split;first reflexivity. split;first reflexivity. split;first reflexivity. split.
     * have Root0:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0.
       have Root1:=ActualFlatEdgeView.ActualFlatEdgeView.view_root u1.
       rewrite Root0 in Root1. have SameState:=Some_inj Root1.
       change(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)=LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state u1)).
       rewrite SameState. reflexivity.
     * split;first exact Past. split;first exact(RFReferenceTokenLedger.RFReferenceTokenLedger.ledger_tokens choices j t0 slots origins old_events Past).
       exact(ledger_next choices j previous a0 t0 a1 t1 slots origins old_events u0 u1 Past Evaluate0).
   + cbn[cat]in Equal. injection Equal as Same Tail. exact(IH rest later earlier_event earlier Tail).
Qed.
Print Assumptions adjacent_views.
End RFReferenceLedgerEdges.
