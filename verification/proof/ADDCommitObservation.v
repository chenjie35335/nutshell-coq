From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane WBUInstructionContract WBUValidCycle CommitObservation.
Module AO := ActualFlatEdgeView.ActualFlatEdgeView.
Module AOL := ActualRegisterLane.ActualRegisterLane.
Theorem add_three_views_reference_observation choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:AO.edge_view choices p0 older i0 s0)
 (v1:AO.edge_view choices p1 s0 i1 s1)
 (v2:AO.edge_view choices p2 s1 i2 s2) :
 Store.acc (7678%num) (AOL.lane_store v0) = from_nat 64 3211443 ->
 is_zero (Store.acc (8256%num) (AOL.lane_store v0)) = false ->
 is_zero (Store.acc (1297%num) (AOL.lane_store v0)) = true ->
 is_zero (Store.acc (8320%num) (AOL.lane_store v0)) = true ->
 is_zero (Store.acc (7922%num) (AOL.lane_store v1)) = true ->
 Store.acc (9773%num) (AOL.lane_store v2) = from_nat 32 3211443 /\
 Store.acc (9772%num) (AOL.lane_store v2) = [::true].
Proof.
 move=> Instruction Capture Reset0 NoFlush Reset1.
 have Captured := WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views
 choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 have Valid := WBUValidCycle.WBUValidCycle.valid_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture Reset0 NoFlush.
 apply (add_commit_observation choices p1 p2 s0 i1 s1 i2 s2 v1 v2); try assumption.
 rewrite Captured Instruction. reflexivity.
Qed.
Print Assumptions add_three_views_reference_observation.
