From Coq Require Import ZArith.
From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane
 ScoreboardCoverageBase ScoreboardIssueEvent ScoreboardSourceBusyView
 ScoreboardWriterExclusion ScoreboardCoverageHistory ScoreboardIssueWriterExclusion NutCoreModel.
Module ScoreboardReachableIssueExclusion.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Import ScoreboardCoverageBase.ScoreboardCoverageBase.
(* Prepared against ScoreboardCoverageHistory; this source is not yet compiled.
   The supplied actual edge view is indexed by the successful run's final state.
   Its root certificate identifies the exact store covered by the history theorem. *)
Theorem capture_src1_excludes_writers {choices phase previous inputs result} trace_inputs
 (view:V.edge_view choices phase previous inputs (C.final_state result)) :
 R.run_circuit choices (@Fcircuit VarOrder.T (0%num) [::lo_module_0]) trace_inputs = Some result ->
 is_zero (Store.acc (8324%num) (L.lane_store view)) = false ->
 Store.acc (46007%num) (L.lane_store view) = [::false] ->
 Store.acc (46181%num) (L.lane_store view) = [::false] ->
 0 < to_nat (Store.acc (8099%num) (L.lane_store view)) ->
 ~ (resident_writer (L.lane_store view) (7680%num) (7588%num) (7586%num)
      (to_nat (Store.acc (8099%num) (L.lane_store view))) \/
    resident_writer (L.lane_store view) (7568%num) (7476%num) (7474%num)
      (to_nat (Store.acc (8099%num) (L.lane_store view)))).
Proof.
 move=> Run Capture NoEX NoWB Positive.
 have Covered := ScoreboardCoverageHistory.ScoreboardCoverageHistory.successful_run_root_coverage
   choices trace_inputs result (V.view_state view) Run (V.view_root view).
 exact (ScoreboardIssueWriterExclusion.ScoreboardIssueWriterExclusion.capture_src1_excludes_writers
   view Covered Capture NoEX NoWB Positive).
Qed.
Print Assumptions capture_src1_excludes_writers.
Theorem capture_src2_excludes_writers {choices phase previous inputs result} trace_inputs
 (view:V.edge_view choices phase previous inputs (C.final_state result)) :
 R.run_circuit choices (@Fcircuit VarOrder.T (0%num) [::lo_module_0]) trace_inputs = Some result ->
 is_zero (Store.acc (8324%num) (L.lane_store view)) = false ->
 Store.acc (46006%num) (L.lane_store view) = [::false] ->
 Store.acc (46130%num) (L.lane_store view) = [::false] ->
 0 < to_nat (Store.acc (8098%num) (L.lane_store view)) ->
 ~ (resident_writer (L.lane_store view) (7680%num) (7588%num) (7586%num)
      (to_nat (Store.acc (8098%num) (L.lane_store view))) \/
    resident_writer (L.lane_store view) (7568%num) (7476%num) (7474%num)
      (to_nat (Store.acc (8098%num) (L.lane_store view)))).
Proof.
 move=> Run Capture NoEX NoWB Positive.
 have Covered := ScoreboardCoverageHistory.ScoreboardCoverageHistory.successful_run_root_coverage
   choices trace_inputs result (V.view_state view) Run (V.view_root view).
 exact (ScoreboardIssueWriterExclusion.ScoreboardIssueWriterExclusion.capture_src2_excludes_writers
   view Covered Capture NoEX NoWB Positive).
Qed.
Print Assumptions capture_src2_excludes_writers.
End ScoreboardReachableIssueExclusion.
