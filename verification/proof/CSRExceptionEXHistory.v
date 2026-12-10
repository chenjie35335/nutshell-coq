From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionHistoryRaw CSRExceptionEXField00Contract CSRExceptionEXField01Contract CSRExceptionEXField02Contract CSRExceptionEXField03Contract CSRExceptionEXField04Contract CSRExceptionEXField05Contract CSRExceptionEXField06Contract CSRExceptionEXField07Contract CSRExceptionEXField08Contract CSRExceptionEXField09Contract CSRExceptionEXField10Contract CSRExceptionEXField11Contract CSRExceptionEXField12Contract CSRExceptionEXField13Contract CSRExceptionEXField14Contract CSRExceptionEXField15Contract.
Module CSRExceptionEXHistory.
Definition width (field:nat) := 1.
Definition source field : VarOrder.T := nth (8357%num) [::(8357%num);(8358%num);(8359%num);(8360%num);(8361%num);(8362%num);(8363%num);(8364%num);(8365%num);(8366%num);(8367%num);(8368%num);(8369%num);(8370%num);(8371%num);(8372%num)] field.
Definition sink field : VarOrder.T := nth (7636%num) [::(7636%num);(7638%num);(7640%num);(7642%num);(7644%num);(7646%num);(7648%num);(7650%num);(7652%num);(7654%num);(7656%num);(7658%num);(7660%num);(7662%num);(7664%num);(7666%num)] field.
Lemma transition choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) field : field < 16 ->
 Store.acc (sink field) (ActualRegisterLane.ActualRegisterLane.lane_store v1) =
 (if is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))
 then LoCircuit.LoCircuit.fit (Fuint (width field)) (Store.acc (sink field) (ActualRegisterLane.ActualRegisterLane.lane_store v0))
 else LoCircuit.LoCircuit.fit (Fuint (width field)) (Store.acc (source field) (ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Proof.
 destruct field as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|field]]]]]]]]]]]]]]]]; intro Bound; try discriminate Bound; cbn [sink source width nth].
 - exact (CSRExceptionEXField00Contract.CSRExceptionEXField00Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField01Contract.CSRExceptionEXField01Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField02Contract.CSRExceptionEXField02Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField03Contract.CSRExceptionEXField03Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField04Contract.CSRExceptionEXField04Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField05Contract.CSRExceptionEXField05Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField06Contract.CSRExceptionEXField06Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField07Contract.CSRExceptionEXField07Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField08Contract.CSRExceptionEXField08Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField09Contract.CSRExceptionEXField09Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField10Contract.CSRExceptionEXField10Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField11Contract.CSRExceptionEXField11Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField12Contract.CSRExceptionEXField12Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField13Contract.CSRExceptionEXField13Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField14Contract.CSRExceptionEXField14Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
 - exact (CSRExceptionEXField15Contract.CSRExceptionEXField15Contract.issue_immediate_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1).
Qed.
Definition correspondence (store:Store.t) tokens origins :=
 forall field, field < 16 -> forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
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
End CSRExceptionEXHistory.
