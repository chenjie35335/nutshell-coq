From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionHistory DUTQueuePacketOriginHistory.
Module EXFunctionIssueWitness.
Definition issue_event choices id store : Prop :=
 exists older inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle id) older inputs states),
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices id states origins /\
 store=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 is_zero(Store.acc (8324%num) store)=false.
Theorem history_has_packet_sources choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 exists origins,
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins /\
 forall id store, stores id=Some store -> issue_event choices id store.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - exists (fun _=>DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared).
   split.
   + exact (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_first
     choices initial_inputs initial k inputs states view Initialize Evaluate).
   + intros id store At. discriminate At.
 - destruct IH as [origins [Origins Witness]].
   exists (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance k
     (ActualFlatEdgeView.ActualFlatEdgeView.view_types v0)
     (ActualRegisterLane.ActualRegisterLane.lane_store v0) origins).
   split.
   + exact (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_next
     choices k older i0 s0 i1 s1 origins v0 v1 Origins Evaluate).
   + intros id store At. unfold EXFunctionHistory.EXFunctionHistory.record_issue in At.
     destruct (is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))) eqn:Capture.
     * exact (Witness id store At).
     * destruct (Nat.eqb id k) eqn:Index; last exact (Witness id store At).
       apply Nat.eqb_eq in Index. subst id.
       inversion At; subst store.
       exists older,i0,s0,origins,v0. exact (conj Origins (conj Logic.eq_refl Capture)).
Qed.
Print Assumptions history_has_packet_sources.
End EXFunctionIssueWitness.
