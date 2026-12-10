From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionHistoryRaw DUTIssuePCContract DUTIssueImmediateContract DUTIssueOperandHold.
Module EXIssuePayloadHistory.
Definition width field := nth 64 [::39;64;64;64] field.
Definition source field : VarOrder.T := nth (8377%num) [::8377%num;8323%num;8326%num;8325%num] field.
Definition sink field : VarOrder.T := nth (7676%num) [::7676%num;7570%num;7574%num;7572%num] field.
Lemma transition choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) field : field < 4 ->
 Store.acc (sink field) (ActualRegisterLane.ActualRegisterLane.lane_store v1) =
 (if is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))
 then LoCircuit.LoCircuit.fit (Fuint (width field)) (Store.acc (sink field) (ActualRegisterLane.ActualRegisterLane.lane_store v0))
 else LoCircuit.LoCircuit.fit (Fuint (width field)) (Store.acc (source field) (ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Proof.
 destruct field as [|[|[|[|field]]]]; intro Bound; try discriminate Bound; cbn [sink source width nth].
 - destruct (is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))) eqn:Enable.
   + exact (DUTIssuePCContract.DUTIssuePCContract.issue_pc_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Enable).
   + exact (DUTIssuePCContract.DUTIssuePCContract.issue_pc_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Enable).
 - exact (DUTIssueImmediateContract.DUTIssueImmediateContract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (DUTIssueOperandHold.DUTIssueOperandHold.issue_left_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (DUTIssueOperandHold.DUTIssueOperandHold.issue_right_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
Qed.
Definition correspondence (store:Store.t) tokens origins :=
 forall field, field < 4 -> forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 Store.acc (sink field) store=LoCircuit.LoCircuit.fit(Fuint (width field))
 (EXFunctionHistory.EXFunctionHistory.field_value (source field)(origins id)).
Lemma advance_correspondence choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 k last tokens stores :
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens ->
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v0) tokens stores ->
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v1)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k
 (ActualRegisterLane.ActualRegisterLane.lane_store v0) tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k
 (ActualRegisterLane.ActualRegisterLane.lane_store v0) stores).
Proof.
 intros [_ [Bound _]] Before.

 unfold correspondence, EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens.
 cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]. intros field Field id.
 have Transition:=transition choices p0 p1 older i0 s0 i1 s1 v0 v1 field Field.
 case: (is_zero(Store.acc (1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
 case: (is_zero(Store.acc (8381%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
 case Capture:(is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - case: (is_zero(Store.acc (8256%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
   intro Slot. rewrite Transition Capture (Before field Field id Slot)
   (EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ id Bound Slot). exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
 - move=>[= <-]. rewrite Transition Capture (EXFunctionHistory.EXFunctionHistory.record_issue_new k _ stores Capture).
   reflexivity.
Qed.
Theorem same_issue_history_payload choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 correspondence (LoCircuit.LoCircuit.current_values state) tokens stores.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate]; intros state Root.
 - unfold correspondence, EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens.
   cbn. intros; discriminate.
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact (Some_inj Other). }
   subst state.
   have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order
   choices k s0 tokens (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens
   choices k s0 tokens stores History).
   exact (advance_correspondence choices (LoFormalExpr.LoFormalExpr.Cycle k)
   (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1 k last tokens stores Order
   (IH _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0))).
Qed.
Print Assumptions same_issue_history_payload.
End EXIssuePayloadHistory.
