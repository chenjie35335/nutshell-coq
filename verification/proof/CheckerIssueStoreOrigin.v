From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import WBIssueStoreOrigin.
Module CheckerIssueStoreOrigin.
Local Opaque NutCoreModel.lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem checker_has_recorded_issue_store choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some id -> exists store,stores id=Some store.
Proof.
 move=> History. destruct History as
 [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 tokens stores v0 v1 History Evaluate]; move=> id Slot.
 - discriminate Slot.
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot.
   cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token] in Slot.
   case: (is_zero(Store.acc (7922%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))) in Slot; last discriminate Slot.
   have [store At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store _ _ _ _ _ History id Slot.
   have [last [_ [_ [Bound _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
   exists store.
   rewrite (EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ id Bound Slot). exact At.
Qed.
Print Assumptions checker_has_recorded_issue_store.
End CheckerIssueStoreOrigin.
