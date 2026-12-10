From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import EXFunctionPacketOrigin.
Module WBIssueStoreOrigin.
Theorem wb_has_recorded_issue_store choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id,EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some id -> exists store,stores id=Some store.
Proof.
 move=> History. destruct History as
 [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 tokens stores v0 v1 History Evaluate]; intros id Slot.
 - discriminate Slot.
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot. cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token] in Slot.
   case: (is_zero (Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))) in Slot; last discriminate.
   case: (is_zero (Store.acc (8320%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))) in Slot; last discriminate.
   case: (is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))) in Slot; first discriminate.
   have [store At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store
   choices k s0 tokens stores History id Slot.
   have [last [_ [Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order
   choices k s0 tokens (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores History).
   exists store. rewrite (EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ id Bound Slot). exact At.
Qed.
Print Assumptions wb_has_recorded_issue_store.
End WBIssueStoreOrigin.
