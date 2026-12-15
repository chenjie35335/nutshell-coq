From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalALUAssertion ActualFlatEdgeView
 ActualRegisterLane LoRunObservation IBFHistory LoExecuteSamplesInversion LoRunSamplesInversion ScoreboardCoverageBase
 ScoreboardFirstEdgeBase ScoreboardSecondEdgeBase ScoreboardCoverageStep.
Module ScoreboardCoverageHistory.





Import ScoreboardCoverageBase.ScoreboardCoverageBase.
Local Opaque lo_module_0 lo_module_0_ports lo_module_0_stmts firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.

Definition state_coverage (states:firrtl.LoCircuit.LoCircuit.circuit_state) : Prop :=
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 pipeline_busy_coverage (firrtl.LoCircuit.LoCircuit.current_values state).

Lemma view_coverage_state choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) -> state_coverage states.
Proof.
 move=> Covered. exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 split; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) | exact Covered].
Qed.

(* Once two genuine resetting=false evaluations have been observed, retain
   their views in the induction context. No initialization is forged into an
   edge_view, and no cycle-step obligation is assumed as a parameter. *)
Lemma execute_tail_coverage choices samples :
 forall index p0 p1 older i0 s0 i1 s1 final
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1),
 pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices index [::lo_module_0] (0%num) samples s1 = Some final ->
 state_coverage final.
Proof.
 elim: samples => [|sample samples IH] index p0 p1 older i0 s0 i1 s1 final v0 v1 Covered.
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. move=> [= <-]. exact (view_coverage_state choices p1 s0 i1 s1 v1 Covered).
 - move=> Execute.
   have [next [Evaluation Run]] :=
     LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv
       choices index [::lo_module_0] (0%num) sample samples s1 final Execute.
   have [v2 _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) s1 sample next Evaluation.
   have NextCovered := ScoreboardCoverageStep.ScoreboardCoverageStep.cycle_preserves_coverage
     choices p0 p1 (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) older i0 s0 i1 s1 sample next v0 v1 v2 Covered.
   exact (IH index.+1 p1 (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) s0 i1 s1 sample next final v1 v2 NextCovered Run).
Qed.

(* Zero samples end at the true Initial result. One sample uses first-edge
   carry. Two samples use the separately established second-edge base before
   the general three-view step becomes applicable. *)
Theorem execute_samples_coverage choices initial_inputs initial samples index final :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::]
   initial_inputs true = Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices index [::lo_module_0] (0%num) samples initial = Some final ->
 state_coverage final.
Proof.
 move=> Initialize. destruct samples as [|sample0 samples].
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. move=> [= <-].
   exact (initial_pipeline_busy_coverage choices initial_inputs initial Initialize).
 - move=> Execute.
   have [state0 [First Tail]] :=
     LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv
       choices index [::lo_module_0] (0%num) sample0 samples initial final Execute.
   have [v0 _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) initial sample0 state0 First.
   destruct samples as [|sample1 samples].
   + cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Tail. inversion Tail; subst final.
     apply (view_coverage_state choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) initial sample0 state0 v0).
     exact (ScoreboardFirstEdgeBase.ScoreboardFirstEdgeBase.first_edge_coverage
       choices initial_inputs initial (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) sample0 state0 v0 Initialize).
   + have [state1 [Second Run]] :=
       LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv
         choices index.+1 [::lo_module_0] (0%num) sample1 samples state0 final Tail.
     have [v1 _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index.+1) state0 sample1 state1 Second.
     have Covered := ScoreboardSecondEdgeBase.ScoreboardSecondEdgeBase.second_edge_coverage
       choices initial_inputs initial (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) sample0 state0
       (firrtl.LoFormalExpr.LoFormalExpr.Cycle index.+1) sample1 state1 v0 v1 Initialize.
     exact (execute_tail_coverage choices samples index.+2 (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) (firrtl.LoFormalExpr.LoFormalExpr.Cycle index.+1)
       initial sample0 state0 sample1 state1 final v0 v1 Covered Run).
Qed.

(* The run-circuit guards and input sampling are exactly the implementation
   used by IBFHistory/LoRunObservation. Initialization sees the actual first
   sample (or zero_sample for an empty input history), with resetting=true. *)
Theorem successful_run_coverage choices inputs result :
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices (@Fcircuit VarOrder.T (0%num) [::lo_module_0]) inputs = Some result ->
 state_coverage (firrtl.LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run.
 have [sample [initial [samples [Initialize Execute]]]] :=
   LoRunSamplesInversion.LoRunSamplesInversion.successful_run_samples
     choices (0%num) [::lo_module_0] inputs result Run.
 exact (execute_samples_coverage choices sample initial samples 0
   (firrtl.LoCircuit.LoCircuit.final_state result) Initialize Execute).
Qed.
Theorem successful_run_root_coverage choices inputs result state :
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices (@Fcircuit VarOrder.T (0%num) [::lo_module_0]) inputs = Some result ->
 firrtl.LoCircuit.LoCircuit.state_at [::] (firrtl.LoCircuit.LoCircuit.final_state result) = Some state ->
 pipeline_busy_coverage (firrtl.LoCircuit.LoCircuit.current_values state).
Proof.
 move=> Run Root.
 have [actual [Actual Covered]] := successful_run_coverage choices inputs result Run.
 rewrite Root in Actual. have Equal := Some_inj Actual. subst actual. exact Covered.
Qed.
Print Assumptions execute_tail_coverage.
Print Assumptions execute_samples_coverage.
Print Assumptions successful_run_coverage.
Print Assumptions successful_run_root_coverage.
End ScoreboardCoverageHistory.
