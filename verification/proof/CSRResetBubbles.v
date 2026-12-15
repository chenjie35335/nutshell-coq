From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ActualReferenceReset PipelineResetCoherence MscratchPhaseControl WBUValidTransition GeneralCommitObservation CheckerValidInitialization EXWBCheckerTokenHistory EXWBCheckerTokenStep.
Module CSRResetBubbles.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids.
Theorem resets_equal {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 8902%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 rewrite ActualReferenceReset.ActualReferenceReset.reference_reset_equal
   MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal. reflexivity.
Qed.
Theorem checker_valid_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 Store.acc 9772%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2)=
 [::is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) &&
    (is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) &&
     is_zero (Store.acc 8320%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) &&
     ~~is_zero (Store.acc 8256%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)))].
Proof.
 have WB:=WBUValidTransition.WBUValidTransition.valid_transition_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have [_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices p1 s0 i1 s1 v1.
 rewrite (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal v0)
   (MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal v1) -CheckerReset.
 case Reset:(is_zero (Store.acc 7922%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))).
 - exact (GeneralCommitObservation.reference_valid_two_views_boolean choices p1 p2 s0 i1 s1 i2 s2 _ v1 v2 Reset WB).
 - exact (GeneralCommitObservation.reference_valid_two_views_reset choices p1 p2 s0 i1 s1 i2 s2 v1 v2 Reset).
Qed.
Corollary preceding_reset_bubble choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 (is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))=false \/
  is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))=false) ->
 Store.acc 9772%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2)=[::false].
Proof.
 move=> [Reset|Reset]; rewrite (checker_valid_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2) Reset.
 - by case: (is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))).
 - reflexivity.
Qed.
Corollary valid_requires_two_clear_resets choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc 9772%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))=true /\
 is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))=true.
Proof.
 move=> Valid.
 case R0:(is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
 case R1:(is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))); try by split.
 all: have Bubble:=preceding_reset_bubble choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2.
 all: have Reset:(is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))=false \/ is_zero (Store.acc 41544%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))=false) by first [left;exact R0|right;exact R1].
 all: rewrite (Bubble Reset) in Valid; discriminate Valid.
Qed.
Theorem first_two_bubbles choices initial_inputs initial k i0 s0 p1 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 Store.acc 9772%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false] /\
 Store.acc 9772%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false].
Proof.
 move=> Initialize. split.
 - exact (CheckerValidInitialization.CheckerValidInitialization.first_edge_reference_valid_zero choices initial_inputs initial _ i0 s0 v0 Initialize).
 - have [_ [WB _]]:=EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.first_slot_validity choices initial_inputs initial k i0 s0 v0 Initialize.
   change (false=NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) 7921%num) in WB.
   have Encoded:=NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean v0. rewrite -WB in Encoded.
   case Reset:(is_zero (Store.acc 7922%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
   + exact (GeneralCommitObservation.reference_valid_two_views_boolean choices _ p1 initial i0 s0 i1 s1 false v0 v1 Reset Encoded).
   + exact (GeneralCommitObservation.reference_valid_two_views_reset choices _ p1 initial i0 s0 i1 s1 v0 v1 Reset).
Qed.
Print Assumptions checker_valid_three_views.
Print Assumptions valid_requires_two_clear_resets.
Print Assumptions first_two_bubbles.
End CSRResetBubbles.
