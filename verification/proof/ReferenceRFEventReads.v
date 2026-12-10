From Coq Require Import List Arith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceRFActiveEffect ReferenceRFIndexedRead EXIssueHistoryPrefix.
Module ReferenceRFEventReads.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque lo_module_0_stmts.

Lemma ledger_origin choices k states tokens stores events :
 ledger_history choices k states tokens stores events ->
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores events v0 v1 History IH Evaluate].
 - exact (EXFunctionHistory.EXFunctionHistory.origin_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact (EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 IH Evaluate).
Qed.

Definition event_prefix choices final_cycle final_stores e : Prop :=
 exists older inputs states tokens past_stores,
 EXFunctionHistory.EXFunctionHistory.origin_history choices (event_cycle e) states tokens past_stores /\
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle(event_cycle e)) older inputs states,
 event_store e=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 event_owner e=EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens /\
 Nat.lt (event_cycle e) final_cycle /\
 forall owner, Nat.lt owner (event_cycle e) -> final_stores owner=past_stores owner.

Lemma prefix_record choices k stores store e :
 event_prefix choices k stores e ->
 event_prefix choices k.+1 (EXFunctionHistory.EXFunctionHistory.record_issue k store stores) e.
Proof.
 intros [older [inputs [states [tokens [past [History [view [Same [Slot [Before Preserved]]]]]]]]]].
 exists older,inputs,states,tokens,past. split; first exact History.
 exists view. split; first exact Same. split; first exact Slot.
 split; first exact (Nat.lt_trans _ _ _ Before (Nat.lt_succ_diag_r k)).
 intros owner Bound.
 rewrite (EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old k store stores owner (Nat.lt_trans _ _ _ Bound Before)).
 exact (Preserved owner Bound).
Qed.

Theorem ledger_event_prefixes choices k states tokens stores events :
 ledger_history choices k states tokens stores events ->
 List.Forall (event_prefix choices k stores) events.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores events v0 v1 History IH Evaluate].
 - constructor.
 - constructor.
   + exists older,i0,s0,tokens,stores. split; first exact (ledger_origin _ _ _ _ _ _ History).
     exists v0. split; first reflexivity. split; first reflexivity.
     split; first exact (Nat.lt_succ_diag_r k).
     intros owner Bound. exact (EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old k (ActualRegisterLane.ActualRegisterLane.lane_store v0) stores owner Bound).
   + apply List.Forall_forall. intros e Member. apply prefix_record.
     exact (proj1 (List.Forall_forall _ _) IH e Member).
Qed.

Theorem event_read choices k stores e p :
 event_prefix choices k stores e ->
 List.In p ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports ->
 let index:=to_nat(Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_source p)(event_store e)) in
 index < 32 /\
 Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_root p)(event_store e)=
 LoCircuit.LoCircuit.fit (Fuint 64)
  (Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier index)(event_store e)).
Proof.
 intros [older [inputs [states [tokens [past [History [view [Same [Slot [Before Preserved]]]]]]]]]] Member.
 cbn zeta. rewrite Same.
 split.
 - exact (proj1 (ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_index p view Member)).
 - exact (ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read p view Member).
Qed.
Print Assumptions ledger_event_prefixes.
Print Assumptions event_read.
Theorem event_read_ledger choices k stores e :
 event_prefix choices k stores e ->
 exists earlier,
 List.Forall (physical_event choices) earlier /\
 List.Forall (recorded_event k stores) earlier /\
 (forall d, List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (event_store e)=
 replay (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) earlier) /\
 (forall p, List.In p ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports ->
 let index:=to_nat(Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_source p)(event_store e)) in
 index < 32 /\ Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_root p)(event_store e)=
 LoCircuit.LoCircuit.fit (Fuint 64)(Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier index)(event_store e))).
Proof.
 intro Prefix.
 destruct Prefix as [older [inputs [states [tokens [past [History [view [Same [Slot [Before Preserved]]]]]]]]]].
 have [state [earlier [Root [Ledger [Physical [Recorded Replay]]]]]]:=same_issue_reference_ledger choices (event_cycle e) states tokens past History.
 have State:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact (Some_inj Other). }
 subst state. exists earlier. split; first exact Physical.
 split.
 - apply List.Forall_forall. intros prior Member owner Owner.
   have [issue_store [At [Bound Word]]]:=proj1(List.Forall_forall _ _) Recorded prior Member owner Owner.
   exists issue_store. split.
   + rewrite (Preserved owner Bound). exact At.
   + split; last exact Word. exact (Nat.lt_trans _ _ _ Bound Before).
 - split.
   + intros d Member. rewrite Same. exact (Replay d Member).
   + intros p Member. cbn zeta. rewrite Same. split.
     * exact (proj1 (ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_index p view Member)).
     * exact (ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read p view Member).
Qed.
Print Assumptions event_read_ledger.

End ReferenceRFEventReads.
