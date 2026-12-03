From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane CommitInstructionContract
 ReferenceInstructionCommit CommitRegisterContract.
Module CO := ActualFlatEdgeView.ActualFlatEdgeView.
Module COL := ActualRegisterLane.ActualRegisterLane.
Theorem add_commit_observation choices first_phase phase older first_inputs middle inputs states
 (before:CO.edge_view choices first_phase older first_inputs middle)
 (after:CO.edge_view choices phase middle inputs states) :
 Store.acc (7920%num) (COL.lane_store before) = from_nat 64 3211443 ->
 is_zero (Store.acc (7922%num) (COL.lane_store before)) = true ->
 Store.acc (7921%num) (COL.lane_store before) = [::true] ->
 Store.acc (9773%num) (COL.lane_store after) = from_nat 32 3211443 /\
 Store.acc (9772%num) (COL.lane_store after) = [::true].
Proof.
 move=> Instruction NoReset Valid. split.
 - apply (reference_instruction_from_commit_register choices phase middle inputs states after).
   have Carry := commit_instruction_two_views choices first_phase phase older first_inputs middle inputs states before after.
   rewrite Carry Instruction. reflexivity.
 - exact (reference_valid_two_views choices first_phase phase older first_inputs middle inputs states before after NoReset Valid).
Qed.
Print Assumptions add_commit_observation.
