From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane
 DUTIssuePCContract WBUPCContract CommitPCContract PCPipelineObservation
 PCSignExtensionArithmetic ParameterizedRFTransitionCone.
Module PCWidthObservation.




Theorem actual_extension_is_sext pc : size pc = 39 ->
 CommitPCContract.CommitPCContract.pc_sign_extension39 pc = sext 25 pc.
Proof. exact (PCSignExtensionArithmetic.PCSignExtensionArithmetic.normalized_extension_is_sext pc). Qed.

Theorem wb_pc_register_width_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 size (Store.acc (7564%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)) = 39.
Proof.
 case Enable: (is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - rewrite (WBUPCContract.WBUPCContract.wbu_pc_hold_two_views
     choices p0 p1 older i0 s0 i1 s1 before after Enable).
   by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - rewrite (WBUPCContract.WBUPCContract.wbu_pc_two_views
     choices p0 p1 older i0 s0 i1 s1 before after Enable).
   by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem ex_pc_register_width_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 size (Store.acc (7676%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)) = 39.
Proof.
 case Enable: (is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - rewrite (DUTIssuePCContract.DUTIssuePCContract.issue_pc_hold_two_views
     choices p0 p1 older i0 s0 i1 s1 before after Enable).
   by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - rewrite (DUTIssuePCContract.DUTIssuePCContract.issue_pc_two_views
     choices p0 p1 older i0 s0 i1 s1 before after Enable).
   by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem wb_pc_input_width choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 39.
Proof.
 rewrite (PCPipelineObservation.PCPipelineObservation.wb_pc_input choices phase previous inputs states view).
 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem checker_pc_canonical_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (8601%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 sext 25 (Store.acc (7919%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 rewrite (CommitPCContract.CommitPCContract.checker_pc_two_views
   choices p0 p1 older i0 s0 i1 s1 before after).
 apply actual_extension_is_sext.
 exact (wb_pc_input_width choices p0 older i0 s0 before).
Qed.
(* The extra actual predecessor establishes EX PC width.  No caller-supplied
   width assumption or architectural-state correspondence premise is needed. *)
Theorem ex_pc_to_checker_canonical_four_views choices pp p0 p1 p2
 older ip sp i0 s0 i1 s1 i2 s2
 (vp:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pp older ip sp)
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 sp i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false ->
 Store.acc (8601%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2) =
 sext 25 (Store.acc (7676%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 move=> Capture.
 have Width := ex_pc_register_width_two_views choices pp p0 older ip sp i0 s0 vp v0.
 rewrite (PCPipelineObservation.PCPipelineObservation.ex_pc_to_checker_three_views
   choices p0 p1 p2 sp i0 s0 i1 s1 i2 s2 v0 v1 v2 Capture).
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 39 _ Width).
 exact (actual_extension_is_sext _ Width).
Qed.
Print Assumptions actual_extension_is_sext.
Print Assumptions wb_pc_register_width_two_views.
Print Assumptions ex_pc_register_width_two_views.
Print Assumptions checker_pc_canonical_two_views.
Print Assumptions ex_pc_to_checker_canonical_four_views.
End PCWidthObservation.
