From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueueOriginExecution DUTIssueSelectedOperands.
Module DUTQueueHistorySelectedOperands.
Theorem history_issue_selected_operands choices k previous inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 exists ex1 wb1 ex2 wb2,
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits (ActualRegisterLane.ActualRegisterLane.lane_store view) ex1 wb1 ex2 wb2 /\
 Store.acc (8326%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 (ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc (8325%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros History Issue.
 have [initial_inputs [initial [first [sample [samples [Initialize [Time Run]]]]]]]:=DUTQueueOriginExecution.DUTQueueOriginExecution.history_execution choices k states origins History.
 have [state [Root Selected]]:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.execute_issue_selected_operands choices initial_inputs initial first sample samples states Initialize Run.
 have RootView:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view.
 rewrite RootView in Root. have Equal:=Some_inj Root. subst state.
 exact (Selected Issue).
Qed.
Print Assumptions history_issue_selected_operands.
End DUTQueueHistorySelectedOperands.
