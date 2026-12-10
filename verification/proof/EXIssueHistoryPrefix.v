From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXFunctionHistory.
Module EXIssueHistoryPrefix.
Lemma recorded_before choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id store,stores id=Some store -> Nat.lt id k.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - intros id store At. discriminate At.
 - intros id store At. unfold EXFunctionHistory.EXFunctionHistory.record_issue in At.
   destruct (is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))).
   + exact (Nat.lt_trans _ _ _ (IH id store At) (Nat.lt_succ_diag_r k)).
   + destruct (Nat.eqb id k) eqn:Same.
     * apply Nat.eqb_eq in Same. subst id. exact (Nat.lt_succ_diag_r k).
     * exact (Nat.lt_trans _ _ _ (IH id store At) (Nat.lt_succ_diag_r k)).
Qed.
Lemma record_old k store stores owner : Nat.lt owner k ->
 EXFunctionHistory.EXFunctionHistory.record_issue k store stores owner=stores owner.
Proof.
 intro Bound.
 exact (EXFunctionHistory.EXFunctionHistory.record_issue_old k store stores (Some owner) owner Bound Logic.eq_refl).
Qed.
Theorem recorded_prefix_preserves_sources choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id store,stores id=Some store ->
 exists older inputs past_states past_tokens past_stores
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle id) older inputs past_states),
 EXFunctionHistory.EXFunctionHistory.origin_history choices id past_states past_tokens past_stores /\
 store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 is_zero (Store.acc (8324%num) store)=false /\
 forall owner,Nat.lt owner id -> stores owner=past_stores owner.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - intros id store At. discriminate At.
 - intros id store At.
   change (EXFunctionHistory.EXFunctionHistory.record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) stores id=Some store) in At.
   unfold EXFunctionHistory.EXFunctionHistory.record_issue in At.
   destruct (is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))) eqn:Capture.
   + have [old [inp [past [tok [orig [view [Past [Same [Issue Preserve]]]]]]]]]:=IH id store At.
     exists old,inp,past,tok,orig,view. split; first exact Past. split; first exact Same. split; first exact Issue.
     intros owner Bound. unfold EXFunctionHistory.EXFunctionHistory.record_issue. rewrite Capture. exact (Preserve owner Bound).
   + destruct (Nat.eqb id k) eqn:Equal.
     * apply Nat.eqb_eq in Equal. subst id. inversion At; subst store.
       exists older,i0,s0,tokens,stores,v0. split; first exact History. split; first reflexivity. split; first exact Capture.
       intros owner Bound. exact (record_old k _ stores owner Bound).
     * have Earlier:=recorded_before choices k s0 tokens stores History id store At.
       have [old [inp [past [tok [orig [view [Past [Same [Issue Preserve]]]]]]]]]:=IH id store At.
       exists old,inp,past,tok,orig,view. split; first exact Past. split; first exact Same. split; first exact Issue.
       intros owner Bound. rewrite (record_old k _ stores owner (Nat.lt_trans _ _ _ Bound Earlier)). exact (Preserve owner Bound).
Qed.
Print Assumptions recorded_before.
Print Assumptions recorded_prefix_preserves_sources.
End EXIssueHistoryPrefix.
