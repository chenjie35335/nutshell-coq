From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUFunctionalCompletion WBUValidTransition PipelineEmptyWBNoFlush MDUStallOwner EXWBCheckerTokenStep.
Module MDUPendingNoFlush.
Theorem pending_next_empty_no_flush choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>FU Live Pending.
 have Complete:=MDUFunctionalCompletion.MDUFunctionalCompletion.mdu_completion_boolean before false FU Live Pending.
 have Empty:Store.acc 7921%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
 { rewrite(WBUValidTransition.WBUValidTransition.valid_transition_two_views choices p0 p1 older i0 s0 i1 s1 before after)Complete.
   by rewrite /= andbF. }
 split;first exact Empty.
 exact(PipelineEmptyWBNoFlush.PipelineEmptyWBNoFlush.empty_wb_no_flush after Empty).
Qed.
Theorem two_pending_owner_transition choices k older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)tokens:
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=from_nat 3 2 ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::true] ->
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false] ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=from_nat 3 2 ->
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::true] ->
 Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false] ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)tokens)=
 (if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)) then EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens else None).
Proof.
 move=>FU0 Live0 Pending0 FU1 Live1 Pending1.
 have[Empty[Flush[ExFlush WBFlush]]]:=pending_next_empty_no_flush choices _ _ _ _ _ _ _ v0 v1 FU0 Live0 Pending0.
 have[Owner Controls]:=MDUStallOwner.MDUStallOwner.pending_owner_transition choices k.+1 s0 i1 s1 i2 s2 v1 v2 tokens FU1 Live1 Pending1.
 rewrite Owner ExFlush. by case:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))).
Qed.
Print Assumptions pending_next_empty_no_flush.
Print Assumptions two_pending_owner_transition.
End MDUPendingNoFlush.
