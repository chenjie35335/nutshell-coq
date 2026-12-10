From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXFunctionHistory RFIssueEffectHistory.
Module EXIssueRFReplay.
Definition issue_prefix choices id store : Prop :=
 exists older inputs states tokens stores
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle id) older inputs states),
 EXFunctionHistory.EXFunctionHistory.origin_history choices id states tokens stores /\
 store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 is_zero (Store.acc (8324%num) store)=false.
Theorem recorded_issue_prefix choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id store, stores id=Some store -> issue_prefix choices id store.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - intros id store At. discriminate At.
 - intros id store At. unfold EXFunctionHistory.EXFunctionHistory.record_issue in At.
   destruct (is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))) eqn:Capture.
   + exact (IH id store At).
   + destruct (Nat.eqb id k) eqn:Same.
     * apply Nat.eqb_eq in Same. subst id. inversion At; subst store.
       exists older,i0,s0,tokens,stores,v0.
       split; first exact History. split; first reflexivity. exact Capture.
     * exact (IH id store At).
Qed.
Theorem recorded_bank_replay choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id store, stores id=Some store ->
 exists past_states past_tokens past_stores words events,
 EXFunctionHistory.EXFunctionHistory.origin_history choices id past_states past_tokens past_stores /\
 RFPendingEffectHistory.RFPendingEffectHistory.history choices id past_states past_tokens words events /\
 (forall owner,words owner=EXFunctionHistory.EXFunctionHistory.field_value (8378%num) (past_stores owner)) /\
 List.Forall RFPendingEffect.RFPendingEffect.physical_contract events /\
 RFPendingEffectHistory.RFPendingEffectHistory.recorded_origins id words events /\
 List.Forall (fun e=>RFPendingEffect.RFPendingEffect.writes e=true -> exists owner,RFPendingEffect.RFPendingEffect.effect_wb_token e=Some owner) events /\
 forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) store=
 RFPendingEffectReplay.RFPendingEffectReplay.replay p events.
Proof.
 intros History id store At.
 have Prefix:=recorded_issue_prefix choices k states tokens stores History id store At.
 destruct Prefix as [older [inputs [past_states [past_tokens [past_stores [view [Past [Same Capture]]]]]]]]. subst store.
 have [words [events [state [Effects [Projection [Root [Physical [Origins [Owned Banks]]]]]]]]]:=
 RFIssueEffectHistory.RFIssueEffectHistory.same_issue_physical_replay choices id past_states past_tokens past_stores Past.
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root.
 inversion Root; subst state.
 exists past_states,past_tokens,past_stores,words,events.
 split; first exact Past. split; first exact Effects. split; first exact Projection.
 split; first exact Physical. split; first exact Origins. split; first exact Owned.
 exact Banks.
Qed.
Print Assumptions recorded_issue_prefix.
Print Assumptions recorded_bank_replay.
End EXIssueRFReplay.
