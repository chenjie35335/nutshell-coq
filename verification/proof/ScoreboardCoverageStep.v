From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane ScoreboardCoverageBase
 ScoreboardCoverageKill ScoreboardResidentWriterView ScoreboardEXClearProtection
 ScoreboardBusyBitView ScoreboardBusyBindings PipelineResetCoherence PipelineFlushCoherence
 ScoreboardCaptureSetsBusy ScoreboardEXWriterOrigin ScoreboardWBWriterOrigin.
Module ScoreboardCoverageStep.



Import ScoreboardCoverageBase.ScoreboardCoverageBase.
Theorem resident_ex_keeps_busy choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) index :
 is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 resident_writer (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) (7680%num) (7588%num) (7586%num) index ->
 0 < index -> index < 32 ->
 nth false (Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2)) index = true.
Proof.
 move=> Reset Flush Covered Writer Positive Bound.
 have [BusyReset _] := PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal
   choices p1 s0 i1 s1 v1.
 have [BusyFlush _] := PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal
   choices p1 s0 i1 s1 v1.
 have [Live [Raw Dest]] := ScoreboardResidentWriterView.ScoreboardResidentWriterView.resident_ex_observations v1 index Writer.
 have Clear := ScoreboardEXClearProtection.ScoreboardEXClearProtection.live_ex_destination_not_cleared
   v1 index Live Raw Dest Positive Bound.
 have Busy := Covered index Positive Bound (or_introl Writer).
 have ResetOff : is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true by rewrite BusyReset.
 have FlushOff : is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true by rewrite BusyFlush.
 have Next := ScoreboardBusyBitView.ScoreboardBusyBitView.busy_next_bit
   choices p0 p1 older i0 s0 i1 s1 v0 v1 index ResetOff FlushOff Positive Bound.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v2 (45968%num) 32 (8145%num)
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_prefix
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_suffix
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1)
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_split
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_after
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_pending_frame.
 by rewrite Carry Next Busy Clear.
Qed.
Theorem normal_cycle_preserves_coverage choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2).
Proof.
 move=> Reset Flush Covered index Positive Bound Writer.
 destruct Writer as [EX|WB].
 - have Origin := ScoreboardEXWriterOrigin.ScoreboardEXWriterOrigin.ex_writer_origin
     choices p1 p2 s0 i1 s1 i2 s2 v1 v2 index Reset Flush EX.
   destruct Origin as [[Capture Dest]|[Hold OldEX]].
   + have [BusyReset _] := PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices p1 s0 i1 s1 v1.
     have [BusyFlush _] := PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal choices p1 s0 i1 s1 v1.
     have ResetOff : is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true by rewrite BusyReset.
     have FlushOff : is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true by rewrite BusyFlush.
     have Encoding : to_nat (from_nat 5 index) = index := @to_nat_from_nat_bounded 5 index Bound.
     have RDPositive : 0 < to_nat (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) by rewrite Dest Encoding.
     have SetResult := ScoreboardCaptureSetsBusy.ScoreboardCaptureSetsBusy.capture_sets_busy_three_views
       choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 ResetOff FlushOff Capture RDPositive.
     by rewrite Dest Encoding in SetResult.
   + exact (resident_ex_keeps_busy choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 index Reset Flush Covered OldEX Positive Bound).
 - have [_ OldEX] := ScoreboardWBWriterOrigin.ScoreboardWBWriterOrigin.next_wb_writer_origin
     choices p1 p2 s0 i1 s1 i2 s2 v1 v2 index WB.
   exact (resident_ex_keeps_busy choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 index Reset Flush Covered OldEX Positive Bound).
Qed.
Theorem cycle_preserves_coverage choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) -> pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2).
Proof.
 move=> Covered.
 case Reset: (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))).
 - case Flush: (is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))).
   + exact (normal_cycle_preserves_coverage choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 Reset Flush Covered).
   + apply (ScoreboardCoverageKill.ScoreboardCoverageKill.kill_establishes_local_coverage choices p1 p2 s0 i1 s1 i2 s2 v1 v2).
     right. exact Flush.
 - apply (ScoreboardCoverageKill.ScoreboardCoverageKill.kill_establishes_local_coverage choices p1 p2 s0 i1 s1 i2 s2 v1 v2).
   left. exact Reset.
Qed.
Print Assumptions resident_ex_keeps_busy.
Print Assumptions normal_cycle_preserves_coverage.
Print Assumptions cycle_preserves_coverage.
End ScoreboardCoverageStep.
