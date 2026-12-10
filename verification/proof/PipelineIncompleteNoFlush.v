From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require EXWBCheckerTokenStep PipelineEmptyWBNoFlush.
Module PipelineIncompleteNoFlush.
Theorem incomplete_next_no_flush choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=> Incomplete.
 apply(PipelineEmptyWBNoFlush.PipelineEmptyWBNoFlush.empty_wb_no_flush after).
 rewrite(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean after).
 rewrite(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_event choices p0 p1 older i0 s0 i1 s1 before after).
 by rewrite Incomplete /= andbF.
Qed.
Print Assumptions incomplete_next_no_flush.
End PipelineIncompleteNoFlush.
