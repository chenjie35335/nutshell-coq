From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import EXPipelineStateTransition DUTIssuePCContract.
Module EXPipelinePCStateTransition.
Import EXPipelineStateTransition.EXPipelineStateTransition.
Import DUTIssuePCContract.DUTIssuePCContract.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.

(* Add the actual 39-bit PC to the checked EX payload/valid snapshot.
   This is a local stage contract, not a retirement-history invariant. *)
Definition ex_pc_snapshot (s:Store.t) : stage_snapshot * bits :=
 (ex_snapshot s, C.fit (Fuint 39) (Store.acc (7676%num) s)).
Definition issue_pc_snapshot (s:Store.t) : stage_snapshot * bits :=
 (issue_snapshot s, C.fit (Fuint 39) (Store.acc (8377%num) s)).

Theorem ex_pc_stage_hold_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (1297%num) (L.lane_store v0)) = true ->
 is_zero (Store.acc (8381%num) (L.lane_store v0)) = true ->
 is_zero (Store.acc (8324%num) (L.lane_store v0)) = true ->
 is_zero (Store.acc (8384%num) (L.lane_store v0)) = true ->
 ex_pc_snapshot (L.lane_store v1) = ex_pc_snapshot (L.lane_store v0).
Proof.
 move=> Reset Flush Capture Consume.
 have Payload := ex_stage_hold_two_views choices p0 p1 older i0 s0 i1 s1
   v0 v1 Reset Flush Capture Consume.
 have PC := issue_pc_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 unfold ex_pc_snapshot. rewrite Payload PC.
 by rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.

Theorem ex_pc_stage_capture_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (1297%num) (L.lane_store v0)) = true ->
 is_zero (Store.acc (8381%num) (L.lane_store v0)) = true ->
 is_zero (Store.acc (8324%num) (L.lane_store v0)) = false ->
 ex_pc_snapshot (L.lane_store v1) = issue_pc_snapshot (L.lane_store v0).
Proof.
 move=> Reset Flush Capture.
 have Payload := ex_stage_capture_two_views choices p0 p1 older i0 s0 i1 s1
   v0 v1 Reset Flush Capture.
 have PC := issue_pc_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 unfold ex_pc_snapshot, issue_pc_snapshot. rewrite Payload PC.
 by rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions ex_pc_stage_hold_two_views.
Print Assumptions ex_pc_stage_capture_two_views.
End EXPipelinePCStateTransition.
