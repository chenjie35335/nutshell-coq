From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXFunctionHistoryRaw EXWBCheckerOrderedHistory.
Module CheckerPastEXOwner.
Theorem checker_past_ex choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists cycle older inputs past_states past_tokens past_stores
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle) older inputs past_states),
 k=cycle.+2 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle past_states past_tokens past_stores /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token past_tokens=Some owner /\
 stores owner=past_stores owner.
Proof.
 intros History owner Slot.
 destruct History as [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 tokens stores v0 v1 History Evaluate];first discriminate Slot.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot.
 cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token]in Slot.
 destruct(is_zero(Store.acc(7922%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0)));last discriminate Slot.
 have [last [_ [_ [BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History).
 have PreserveWB:=EXFunctionHistory.EXFunctionHistory.record_issue_old k (ActualRegisterLane.ActualRegisterLane.lane_store v0) stores _ owner BoundWB Slot.
 destruct History as [initial_inputs initial k inputs states view Initialize Evaluate0 |
 j previous a0 t0 a1 t1 slots origin u0 u1 Past Evaluate0];first discriminate Slot.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot.
 cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]in Slot.
 destruct(is_zero(Store.acc(1297%num)(ActualRegisterLane.ActualRegisterLane.lane_store u0)) &&
 is_zero(Store.acc(8320%num)(ActualRegisterLane.ActualRegisterLane.lane_store u0)) &&
 ~~is_zero(Store.acc(8256%num)(ActualRegisterLane.ActualRegisterLane.lane_store u0)));last discriminate Slot.
 have [last0 [_ [BoundEX _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Past).
 have PreserveEX:=EXFunctionHistory.EXFunctionHistory.record_issue_old j (ActualRegisterLane.ActualRegisterLane.lane_store u0) origin _ owner BoundEX Slot.
 exists j,previous,a0,t0,slots,origin,u0.
 split;first reflexivity. split;first exact Past. split;first exact Slot.
 rewrite PreserveWB. exact PreserveEX.
Qed.
Print Assumptions checker_past_ex.
End CheckerPastEXOwner.
