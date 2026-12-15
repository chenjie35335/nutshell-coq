From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardFirstEdgeBase ScoreboardCoverageBase ScoreboardCoverageKill
 ScoreboardBusyBindings ScoreboardBusyTransition ScoreboardBusyBitView
 ScoreboardBusyBitFacts ScoreboardSetMask ScoreboardIndexBits
 ScoreboardEXWriterOrigin ScoreboardWBWriterOrigin
 PipelineResetCoherence PipelineFlushCoherence.
Module ScoreboardSecondEdgeBase.





Import ScoreboardCoverageBase.ScoreboardCoverageBase.

(* The first hardware edge has no preceding edge_view. Derive its busy width
   directly from the actual Initial evaluator state, then use the checked
   transition/bit algebra; do not fabricate a predecessor view. *)
Theorem first_capture_sets_busy choices initial_inputs initial p0 i0 s0 p1 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 initial i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) index :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = true ->
 is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = true ->
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false ->
 Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) = from_nat 5 index ->
 0 < index -> index < 32 ->
 nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) index = true.
Proof.
 move=> Initialize Reset Flush Capture Dest Positive Bound.
 have [_ [_ Busy]] := ScoreboardFirstEdgeBase.ScoreboardFirstEdgeBase.first_edge_base
   choices initial_inputs initial p0 i0 s0 v0 Initialize.
 have BW : size (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = 32.
 { by rewrite Busy size_nseq. }
 have [CW SW] := ScoreboardBusyBitView.ScoreboardBusyBitView.mask_widths v0.
 have RDWidth : size (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = 5.
 { by rewrite Dest size_from_nat. }
 have SetBit : nth false (Store.acc (46029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) index = true.
 { rewrite (ScoreboardSetMask.ScoreboardSetMask.capture_sets_issue_destination v0 Capture).
   by rewrite (ScoreboardIndexBits.ScoreboardIndexBits.onehot_at_encoded _ index RDWidth Bound) Dest eqxx. }
 have Next : nth false (Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))) index = true.
 { rewrite (ScoreboardBusyTransition.ScoreboardBusyTransition.busy_next_transition v0).
   unfold ScoreboardBusyTransition.ScoreboardBusyTransition.transition_value.
   rewrite Reset Flush.
   exact (ScoreboardBusyBitFacts.ScoreboardBusyBitFacts.normal_set_wins
     _ _ _ index BW SW CW Positive Bound SetBit). }
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (45968%num) 32 (8145%num)
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_prefix
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_suffix
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_split
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_after
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_pending_frame.
 by rewrite Carry.
Qed.

Theorem second_edge_coverage choices initial_inputs initial p0 i0 s0 p1 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 initial i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 move=> Initialize.
 case Reset: (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))); last first.
 - apply (ScoreboardCoverageKill.ScoreboardCoverageKill.kill_establishes_local_coverage
     choices p0 p1 initial i0 s0 i1 s1 v0 v1).
   left. exact Reset.
 case Flush: (is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))); last first.
 - apply (ScoreboardCoverageKill.ScoreboardCoverageKill.kill_establishes_local_coverage
     choices p0 p1 initial i0 s0 i1 s1 v0 v1).
   right. exact Flush.
 have [EX [_ _]] := ScoreboardFirstEdgeBase.ScoreboardFirstEdgeBase.first_edge_base
   choices initial_inputs initial p0 i0 s0 v0 Initialize.
 move=> index Positive Bound Writer.
 destruct Writer as [EXWriter|WBWriter].
 - have Origin := ScoreboardEXWriterOrigin.ScoreboardEXWriterOrigin.ex_writer_origin
     choices p0 p1 initial i0 s0 i1 s1 v0 v1 index Reset Flush EXWriter.
   destruct Origin as [[Capture Dest]|[Hold [Live _]]].
   + have [BusyReset _] := PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal
       choices p0 initial i0 s0 v0.
     have [BusyFlush _] := PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal
       choices p0 initial i0 s0 v0.
     have ResetOff : is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = true by rewrite BusyReset.
     have FlushOff : is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = true by rewrite BusyFlush.
     exact (first_capture_sets_busy choices initial_inputs initial p0 i0 s0 p1 i1 s1
       v0 v1 index Initialize ResetOff FlushOff Capture Dest Positive Bound).
   + rewrite EX in Live. discriminate Live.
 - have [_ [Live _]] := ScoreboardWBWriterOrigin.ScoreboardWBWriterOrigin.next_wb_writer_origin
     choices p0 p1 initial i0 s0 i1 s1 v0 v1 index WBWriter.
   rewrite EX in Live. discriminate Live.
Qed.
Print Assumptions first_capture_sets_busy.
Print Assumptions second_edge_coverage.
End ScoreboardSecondEdgeBase.
