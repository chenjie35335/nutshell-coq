From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUFunctionalCompletion DUTIssueCaptureProgress DUTIssueControlHold DUTIssueOperandHold EXWBCheckerTokenStep.
Module MDUStallOwner.
Theorem pending_disables_issue {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>FU Live Pending.
 have Complete:=MDUFunctionalCompletion.MDUFunctionalCompletion.mdu_completion_boolean view false FU Live Pending.
 have Disabled:is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Complete.
 split;first exact Disabled.
 case Issue:(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Active:is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Live.
 have Progress:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices phase previous inputs states view Issue Active.
 by rewrite Disabled in Progress.
Qed.
Theorem pending_owner_transition choices cycle older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1) tokens:
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=
 (if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))&&is_zero(Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) then EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens else None) /\
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store before) /\
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store before) /\
 Store.acc 7962%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 7962%num(ActualRegisterLane.ActualRegisterLane.lane_store before) /\
 Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof.
 move=>FU Live Pending.
 have [Complete Issue]:=pending_disables_issue before FU Live Pending.
 split.
 - cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token].
   rewrite Issue Complete. by case:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));case:(is_zero(Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - exact(DUTIssueControlHold.DUTIssueControlHold.issue_controls_hold_two_views choices _ _ _ _ _ _ _ before after Issue).
Qed.
Print Assumptions pending_disables_issue.
Print Assumptions pending_owner_transition.
End MDUStallOwner.
