From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceRFActiveEffect ReferenceRFEventReads EXIssueHistoryPrefix.
Module EXIssueReferenceLedgerPrefix.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition issue_prefix choices final_stores events owner issue_store : Prop :=
 exists older inputs states tokens stores newer earlier
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle owner)older inputs states),
 ledger_history choices owner states tokens stores earlier /\
 issue_store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 is_zero(Store.acc(8324%num)issue_store)=false /\
 events=newer++LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)::earlier /\
 List.Forall(fun e=>Nat.lt owner(event_cycle e))newer /\
 forall id,Nat.lt id owner -> final_stores id=stores id.
Lemma prefix_record choices k store slot final_stores events owner issue_store :
 Nat.lt owner k -> issue_prefix choices final_stores events owner issue_store ->
 issue_prefix choices(EXFunctionHistory.EXFunctionHistory.record_issue k store final_stores)(LedgerEvent k store slot::events)owner issue_store.
Proof.
 intros Bound [older[inputs[states[tokens[stores[newer[earlier[view[History[Same[Capture[Events[Later Preserve]]]]]]]]]]]]].
 exists older,inputs,states,tokens,stores,(LedgerEvent k store slot::newer),earlier,view.
 split;first exact History. split;first exact Same. split;first exact Capture. split.
 - cbn[cat]. by rewrite Events.
 - split;first(constructor;[exact Bound|exact Later]).
   intros id Before. rewrite(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old k store final_stores id (Nat.lt_trans _ _ _ Before Bound)). exact(Preserve id Before).
Qed.
Theorem ledger_issue_prefixes choices k states tokens stores events
 (History:ledger_history choices k states tokens stores events) :
 forall owner issue_store,stores owner=Some issue_store -> issue_prefix choices stores events owner issue_store.
Proof.
 induction History as[initial_inputs initial k inputs states view Initialize Evaluate|k older i0 s0 i1 s1 tokens stores events v0 v1 History IH Evaluate].
 - intros owner issue_store At. discriminate At.
 - intros owner issue_store At.
   have Origins:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events History.
   change(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores owner=Some issue_store)in At.
   unfold EXFunctionHistory.EXFunctionHistory.record_issue in At.
   destruct(is_zero(Store.acc(8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0)))eqn:Capture.
   + have Bound:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices k s0 tokens stores Origins owner issue_store At.
     exact(prefix_record choices k _ _ stores events owner issue_store Bound(IH owner issue_store At)).
   + destruct(Nat.eqb owner k)eqn:Equal.
     * apply Nat.eqb_eq in Equal. subst owner. injection At as SameStore. subst issue_store.
       exists older,i0,s0,tokens,stores,[::],events,v0.
       split;first exact History. split;first reflexivity. split;first exact Capture. split;first reflexivity. split;first constructor.
       intros id Before. exact(EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old k _ stores id Before).
     * have Bound:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices k s0 tokens stores Origins owner issue_store At.
       exact(prefix_record choices k _ _ stores events owner issue_store Bound(IH owner issue_store At)).
Qed.
Theorem same_issue_ledger_prefixes choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) :
 exists state events,
 LoCircuit.LoCircuit.state_at[::]states=Some state /\
 ledger_history choices k states tokens stores events /\
 List.Forall(physical_event choices)events /\
 List.Forall(recorded_event k stores)events /\
 (forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.current_values state)=
 replay(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))events) /\
 forall owner issue_store,stores owner=Some issue_store -> issue_prefix choices stores events owner issue_store.
Proof.
 have [state[events[Root[Ledger[Physical[Recorded Replay]]]]]]:=same_issue_reference_ledger choices k states tokens stores History.
 exists state,events. split;first exact Root. split;first exact Ledger. split;first exact Physical. split;first exact Recorded. split;first exact Replay.
 exact(ledger_issue_prefixes choices k states tokens stores events Ledger).
Qed.
Print Assumptions ledger_issue_prefixes.
Print Assumptions same_issue_ledger_prefixes.
End EXIssueReferenceLedgerPrefix.
