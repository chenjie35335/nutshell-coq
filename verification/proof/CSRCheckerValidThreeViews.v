From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane PipelineResetCoherence MscratchPhaseControl WBUValidTransition GeneralCommitObservation.
Module CSRCheckerValidThreeViews.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids.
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
Print Assumptions checker_valid_three_views.
End CSRCheckerValidThreeViews.
