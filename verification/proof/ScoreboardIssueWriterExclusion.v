From Coq Require Import ZArith.
From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane
 ScoreboardCoverageBase ScoreboardIssueEvent ScoreboardSourceBusyView
 ScoreboardWriterExclusion.
Module ScoreboardIssueWriterExclusion.


Import ScoreboardCoverageBase.ScoreboardCoverageBase.
(* Conditional composition. Reachable coverage must still be supplied by the
   checked history theorem; this module does not assume ISA correspondence. *)
Theorem capture_src1_excludes_writers {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (46007%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46181%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 0 < to_nat (Store.acc (8099%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 ~ (resident_writer (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (7680%num) (7588%num) (7586%num)
      (to_nat (Store.acc (8099%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) \/
    resident_writer (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (7568%num) (7476%num) (7474%num)
      (to_nat (Store.acc (8099%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 move=> Covered Capture NoEX NoWB Positive.
 have Admission := ScoreboardIssueEvent.ScoreboardIssueEvent.capture_src1_admission view Capture NoEX NoWB.
 have Free := ScoreboardSourceBusyView.ScoreboardSourceBusyView.src1_busy_clear view Admission.
 have [Bound _] := ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties
   view (8099%num) (or_introl Logic.eq_refl).
 exact (ScoreboardWriterExclusion.ScoreboardWriterExclusion.free_nonzero_has_no_resident_writer
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ Covered Positive Bound Free).
Qed.
Print Assumptions capture_src1_excludes_writers.
Theorem capture_src2_excludes_writers {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (46006%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46130%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 0 < to_nat (Store.acc (8098%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 ~ (resident_writer (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (7680%num) (7588%num) (7586%num)
      (to_nat (Store.acc (8098%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) \/
    resident_writer (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (7568%num) (7476%num) (7474%num)
      (to_nat (Store.acc (8098%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 move=> Covered Capture NoEX NoWB Positive.
 have Admission := ScoreboardIssueEvent.ScoreboardIssueEvent.capture_src2_admission view Capture NoEX NoWB.
 have Free := ScoreboardSourceBusyView.ScoreboardSourceBusyView.src2_busy_clear view Admission.
 have [Bound _] := ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties
   view (8098%num) (or_intror (or_introl Logic.eq_refl)).
 exact (ScoreboardWriterExclusion.ScoreboardWriterExclusion.free_nonzero_has_no_resident_writer
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ Covered Positive Bound Free).
Qed.
Print Assumptions capture_src2_excludes_writers.
End ScoreboardIssueWriterExclusion.
