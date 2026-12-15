From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane ScoreboardCoverageBase
 EXValidTransition WBUValidTransition EXValidBindings WBUControlBindings PipelineFlushCoherence.
Module ScoreboardCoverageKill.



Theorem killed_valid_registers choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false \/
  is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false) ->
 Store.acc (7680%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) = [::false] /\
 Store.acc (7568%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) = [::false].
Proof.
 move=> Kill.
 have EXCarry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (7680%num) 1 (1298%num)
   EXValidBindings.EXValidBindings.valid_decl_prefix EXValidBindings.EXValidBindings.valid_decl_suffix
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) EXValidBindings.EXValidBindings.valid_decl_split
   EXValidBindings.EXValidBindings.valid_decl_after EXValidBindings.EXValidBindings.valid_pending_frame.
 have WBCarry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (7568%num) 1 (1298%num)
   WBUControlBindings.WBUControlBindings.valid_decl_prefix WBUControlBindings.WBUControlBindings.valid_decl_suffix
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) WBUControlBindings.WBUControlBindings.valid_decl_split
   WBUControlBindings.WBUControlBindings.valid_decl_after WBUControlBindings.WBUControlBindings.valid_pending_frame.
 have [_ FlushEqual] := PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal
   choices p0 older i0 s0 v0.
 rewrite EXCarry WBCarry (EXValidTransition.EXValidTransition.valid_next_transition v0)
   (WBUValidTransition.WBUValidTransition.valid_next_transition v0) -FlushEqual.
 destruct Kill as [Reset|Flush].
 - by rewrite Reset.
 - rewrite Flush. by case: (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Qed.
Theorem kill_establishes_local_coverage choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false \/
  is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false) ->
 ScoreboardCoverageBase.ScoreboardCoverageBase.pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 move=> Kill.
 have [EX WB] := killed_valid_registers choices p0 p1 older i0 s0 i1 s1 v0 v1 Kill.
 move=> index Positive Bound Writer.
 destruct Writer as [[Live _]|[Live _]].
 - rewrite EX in Live. discriminate Live.
 - rewrite WB in Live. discriminate Live.
Qed.
Print Assumptions killed_valid_registers.
Print Assumptions kill_establishes_local_coverage.
End ScoreboardCoverageKill.
