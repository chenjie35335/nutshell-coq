From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXDestinationHistory WBUControlFields.
Module WBDestinationHistory.
Definition correspondence (store:Store.t) tokens origins :=
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some id ->
 Store.acc (8027%num) store=LoCircuit.LoCircuit.fit (Fuint 5) (EXFunctionHistory.EXFunctionHistory.field_value (8332%num) (origins id)).
Lemma advance_correspondence choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) k last tokens stores :
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last tokens ->
 EXDestinationHistory.EXDestinationHistory.correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v0) tokens stores ->
 correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v1) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k (ActualRegisterLane.ActualRegisterLane.lane_store v0) tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) stores).
Proof.
 intros [_ [Bound _]] Before.
 unfold correspondence,EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. intros id.
 case: (is_zero (Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
 case: (is_zero (Store.acc (8320%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
 case Capture: (is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); first discriminate.
 move=> Slot.
 have [_ [Transition _]]:=WBUControlFields.WBUControlFields.control_fields_two_views
 choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 rewrite Transition (Before id Slot) (EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ id Bound Slot).
 exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Theorem same_issue_history_destination choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state -> correspondence (LoCircuit.LoCircuit.current_values state) tokens stores.
Proof.
 move=> History. destruct History as
 [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 tokens stores v0 v1 History Evaluate]; intros state Root.
 - unfold correspondence,EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens. cbn. intros;discriminate.
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact (Some_inj Other). }
   subst state.
   have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order
   choices k s0 tokens (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores History).
   have Before:=EXDestinationHistory.EXDestinationHistory.same_issue_history_destination
   choices k s0 tokens stores History (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   exact (advance_correspondence choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1)
   older i0 s0 i1 s1 v0 v1 k last tokens stores Order Before).
Qed.
Print Assumptions same_issue_history_destination.
End WBDestinationHistory.
