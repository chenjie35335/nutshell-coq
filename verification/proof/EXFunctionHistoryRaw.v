From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionHistory EXFunctionRawRoute.
Module EXFunctionHistoryRaw.
Lemma history_projects_tokens choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k states tokens.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - exact (EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.history_first
   choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact (EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.history_next
   choices k older i0 s0 i1 s1 tokens v0 v1 IH Evaluate).
Qed.
Lemma history_function_correspondence choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 EXFunctionHistory.EXFunctionHistory.function_correspondence
   (LoCircuit.LoCircuit.current_values state) tokens stores.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate]; intros state Root.
 - unfold EXFunctionHistory.EXFunctionHistory.function_correspondence,
   EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens. cbn. intros; discriminate.
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1.
     rewrite Root in Other. exact (Some_inj Other). }
   subst state.
   have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order
     choices k s0 tokens (history_projects_tokens choices k s0 tokens stores History).
   exact (EXFunctionHistory.EXFunctionHistory.advance_function_correspondence choices
     (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1)
     older i0 s0 i1 s1 v0 v1 k last tokens stores Order
     (IH _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0))).
Qed.
Lemma raw_equals_observed_after choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (7594%num)(ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 Store.acc (41617%num)(ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 rewrite (DUTIssueControlContract.DUTIssueControlContract.observed_func v1)
   (EXFunctionRawRoute.EXFunctionRawRoute.raw_function_transition choices p0 p1 older i0 s0 i1 s1 v0 v1).
 symmetry. exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Theorem history_raw_functions choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 Store.acc (7594%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit (Fuint 7)(EXFunctionHistory.EXFunctionHistory.field_value (8336%num)(stores id)) /\
 Store.acc (7966%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit (Fuint 7)(EXFunctionHistory.EXFunctionHistory.field_value (8336%num)(stores id)).
Proof.
 intros History.
 have Functions:=history_function_correspondence choices k states tokens stores History.
 destruct History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History Evaluate].
 - intros state Root id Slot. discriminate Slot.
 - intros state Root id Slot.
   have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1.
     rewrite Root in Other. exact (Some_inj Other). }
   have Function:=Functions state Root id Slot.
   subst state.
   have Raw:=raw_equals_observed_after choices (LoFormalExpr.LoFormalExpr.Cycle k)
     (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1.
   split; first by rewrite Raw.
   rewrite (EXFunctionRawRoute.EXFunctionRawRoute.observed_function _ _ _ _ _ v1) Raw Function.
   exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Print Assumptions history_raw_functions.
End EXFunctionHistoryRaw.
