From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryOriginalPrefixGhostProjection EXMemoryReportExecutionAncestorFacts.
Module MemoryOriginalPrefixLinkedLabels.
Module G:=MemoryOriginalPrefixGhostProjection.MemoryOriginalPrefixGhostProjection.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Theorem project_point q choices initial whole(point:P.point choices):
 PF.actual_execution q choices initial whole point ->G.history q choices initial whole(P.cycle choices point)(A.lane_store(P.actual choices point))(P.tokens choices point)(P.stores choices point)(P.entry choices point)(P.labels choices point).
Proof.
 move=>Actual.
 exact(G.project q choices initial whole(P.cycle choices point)(P.previous choices point)(P.inputs choices point)(P.states choices point)(P.actual choices point)(P.tokens choices point)(P.stores choices point)(P.entry choices point)(P.labels choices point)(P.cache choices point)(P.query choices point)(P.output choices point)Actual).
Qed.
(* Equal edge numbers are useful only AFTER both histories have been anchored
   to the same original inputs and initial state. This is not predecessor
   uniqueness inferred from a common final store. Cache fields are excluded. *)
Theorem same_cycle_labels q choices initial whole left right:
 PF.actual_execution q choices initial whole left ->PF.actual_execution q choices initial whole right ->
 P.cycle choices left= P.cycle choices right ->P.labels choices left= P.labels choices right.
Proof.
 move=>Left Right Cycle.
 have L:=project_point q choices initial whole left Left.
 have R:=project_point q choices initial whole right Right.
 have R0:G.history q choices initial whole(P.cycle choices left)(A.lane_store(P.actual choices right))(P.tokens choices right)(P.stores choices right)(P.entry choices right)(P.labels choices right).
 { rewrite Cycle. exact R. }
 have[_[_[_[_ Labels]]]]:=G.unique q choices initial whole(P.cycle choices left)(A.lane_store(P.actual choices left))(P.tokens choices left)(P.stores choices left)(P.entry choices left)(P.labels choices left)L
 (A.lane_store(P.actual choices right))(P.tokens choices right)(P.stores choices right)(P.entry choices right)(P.labels choices right)R0.
 exact Labels.
Qed.
Theorem shared_actual_target_labels q choices initial whole left right after:
 P.link q choices initial whole left after ->P.link q choices initial whole right after ->P.labels choices left= P.labels choices right.
Proof.
 move=>Left Right.
 have LC:=PF.link_cycle q choices initial whole left after Left.
 have RC:=PF.link_cycle q choices initial whole right after Right.
 have Cycle:P.cycle choices left= P.cycle choices right.
 { apply Nat.succ_inj. by rewrite -LC -RC. }
 exact(same_cycle_labels q choices initial whole left right(PF.link_left_execution q choices initial whole left after Left)(PF.link_left_execution q choices initial whole right after Right)Cycle).
Qed.
Print Assumptions shared_actual_target_labels.
End MemoryOriginalPrefixLinkedLabels.
