From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionIssueWitness DUTQueueOriginExecution ScoreboardCoverageHistory ScoreboardIssueWriterExclusion DUTWBForwardingWriterExclusion.
Module EXIssueWriterExclusion.
Definition resident_pipeline_writer store index :=
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer store (7680%num) (7588%num) (7586%num) index \/
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer store (7568%num) (7476%num) (7474%num) index.
Theorem event_coverage choices id store :
 EXFunctionIssueWitness.EXFunctionIssueWitness.issue_event choices id store ->
 ScoreboardCoverageBase.ScoreboardCoverageBase.pipeline_busy_coverage store.
Proof.
 intros [older [inputs [states [origins [view [History [Same Capture]]]]]]]. subst store.
 have [initial_inputs [initial [first [sample [samples [Initialize [Time Run]]]]]]]:=
 DUTQueueOriginExecution.DUTQueueOriginExecution.history_execution choices id states origins History.
 have [state [Root Covered]]:=ScoreboardCoverageHistory.ScoreboardCoverageHistory.execute_samples_coverage
 choices initial_inputs initial (sample::samples) first states Initialize Run.
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root.
 inversion Root; subst state. exact Covered.
Qed.
Theorem recorded_issue_exclusion choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id store, stores id=Some store ->
 (Store.acc (46007%num) store=[::false] -> Store.acc (46181%num) store=[::false] ->
  0 < to_nat (Store.acc (8099%num) store) ->
  ~resident_pipeline_writer store (to_nat (Store.acc (8099%num) store))) /\
 (Store.acc (46006%num) store=[::false] -> Store.acc (46130%num) store=[::false] ->
  0 < to_nat (Store.acc (8098%num) store) ->
  ~resident_pipeline_writer store (to_nat (Store.acc (8098%num) store))).
Proof.
 intros History id store At.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have Event:=Witness id store At. have Covered:=event_coverage choices id store Event.
 destruct Event as [older [inputs [past [past_origins [view [Past [Same Capture]]]]]]]. subst store.
 split.
 - intros NoEX NoWB Positive.
   exact (ScoreboardIssueWriterExclusion.ScoreboardIssueWriterExclusion.capture_src1_excludes_writers view Covered Capture NoEX NoWB Positive).
 - intros NoEX NoWB Positive.
   exact (ScoreboardIssueWriterExclusion.ScoreboardIssueWriterExclusion.capture_src2_excludes_writers view Covered Capture NoEX NoWB Positive).
Qed.
Theorem recorded_wb_exclusion choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall id store, stores id=Some store -> forall right,
 Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right) store=[::false] ->
 Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right) store=[::true] ->
 ~ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer store (7680%num) (7588%num) (7586%num)
 (to_nat (Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) store)).
Proof.
 intros History id store At right NoEX YesWB.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have Event:=Witness id store At.
 destruct Event as [older [inputs [past [past_origins [view [Past [Same Capture]]]]]]]. subst store.
 exact (DUTWBForwardingWriterExclusion.DUTWBForwardingWriterExclusion.wb_selected_excludes_ex view right NoEX YesWB).
Qed.
Print Assumptions recorded_wb_exclusion.
Print Assumptions event_coverage.
Print Assumptions recorded_issue_exclusion.
End EXIssueWriterExclusion.
