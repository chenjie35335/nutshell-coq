From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane
 ScoreboardCoverageBase EXValidTransition EXValidFields EXValidBindings
 DUTIssueControlContract DUTIssueControlHold ScoreboardSetMask
 ParameterizedRFTransitionCone.
Module ScoreboardEXWriterOrigin.



Import ScoreboardCoverageBase.ScoreboardCoverageBase.
Import DUTIssueControlContract.DUTIssueControlContract.
Lemma ex_valid_observed {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8009%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7680%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply EXValidFields.EXValidFields.control_reference.
 - cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto.
 - cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto.
Qed.
(* Every surviving EX writer either came from this cycle's capture (whose
   destination is therefore set in the scoreboard), or was already resident.
   This does not assume the scoreboard coverage invariant itself. *)
Theorem ex_writer_origin choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) index :
 is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = true ->
 is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = true ->
 resident_writer (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) (7680%num) (7588%num) (7586%num) index ->
 (is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false /\
  Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) = from_nat 5 index) \/
 (is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = true /\
  resident_writer (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) (7680%num) (7588%num) (7586%num) index).
Proof.
 move=> Reset Flush [Live [Wen Dest]].
 rewrite -(ex_valid_observed v1) in Live.
 rewrite -(observed_wen v1) in Wen.
 rewrite -(observed_dest v1) in Dest.
 have ValidTransition := EXValidTransition.EXValidTransition.valid_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 rewrite Reset Flush in ValidTransition.
 have [_ [_ [DestTransition WenTransition]]] :=
   DUTIssueControlHold.DUTIssueControlHold.issue_controls_transition_two_views
     choices p0 p1 older i0 s0 i1 s1 v0 v1.
 case Capture: (is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - right. split; first reflexivity.
   rewrite Capture in ValidTransition DestTransition WenTransition.
   have OldLive : is_zero (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7680%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))) = false.
   { case Consume: (is_zero (Store.acc (8384%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))) in ValidTransition.
     - by rewrite -ValidTransition.
     - rewrite ValidTransition in Live. discriminate Live. }
   unfold resident_writer. split; first exact OldLive. split.
   + by rewrite -(observed_wen v0) -WenTransition.
   + by rewrite -(observed_dest v0) -DestTransition.
 - left. split; first reflexivity.
   rewrite Capture in DestTransition.
   have [Width RD] := ScoreboardSetMask.ScoreboardSetMask.issue_rd_views v0.
   have IssueWidth : size (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = 5 by rewrite RD.
   have FitRD := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width
     5 (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) IssueWidth.
   by rewrite -FitRD -DestTransition.
Qed.
Print Assumptions ex_writer_origin.
End ScoreboardEXWriterOrigin.
