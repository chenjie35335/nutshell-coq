From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MDUMultiplierRegister44900 MDUMultiplierRegister44899 MDUMultiplierRegister44897 MDUMultiplierRegister44895 MDUMultiplierRegister44896 MDUMultiplierRegister44893 MDUMultiplierRegister44892 MDUMultiplierRegister44890 MDUMultiplierRegister44891.
Module MDUMultiplierPipelineAlignment.
Theorem four_edge_alignment choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p3 s2 i3 s3)
 (v4:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p4 s3 i4 s4):
Store.acc 44891%num(ActualRegisterLane.ActualRegisterLane.lane_store v4)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)) /\
Store.acc 44900%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 44400%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)) /\
Store.acc 44899%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 44398%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)) /\
Store.acc 44896%num(ActualRegisterLane.ActualRegisterLane.lane_store v4)=LoCircuit.LoCircuit.fit(Fsint 130)(LoCircuit.LoCircuit.fit(Fsint 130)(LoCircuit.LoCircuit.fit(Fsint 130)(Store.acc 44898%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)))).
Proof.
 repeat split.
 - rewrite(MDUMultiplierRegister44891.MDUMultiplierRegister44891.actual_current choices _ _ _ _ _ _ _ v3 v4).
   rewrite(MDUMultiplierRegister44890.MDUMultiplierRegister44890.actual_current choices _ _ _ _ _ _ _ v2 v3).
   rewrite(MDUMultiplierRegister44892.MDUMultiplierRegister44892.actual_current choices _ _ _ _ _ _ _ v1 v2).
   rewrite(MDUMultiplierRegister44893.MDUMultiplierRegister44893.actual_current choices _ _ _ _ _ _ _ v0 v1).
   by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - exact(MDUMultiplierRegister44900.MDUMultiplierRegister44900.actual_current choices _ _ _ _ _ _ _ v0 v1).
 - exact(MDUMultiplierRegister44899.MDUMultiplierRegister44899.actual_current choices _ _ _ _ _ _ _ v0 v1).
 - rewrite(MDUMultiplierRegister44896.MDUMultiplierRegister44896.actual_current choices _ _ _ _ _ _ _ v3 v4).
   rewrite(MDUMultiplierRegister44895.MDUMultiplierRegister44895.actual_current choices _ _ _ _ _ _ _ v2 v3).
   rewrite(MDUMultiplierRegister44897.MDUMultiplierRegister44897.actual_current choices _ _ _ _ _ _ _ v1 v2).
   reflexivity.
Qed.
Print Assumptions four_edge_alignment.
End MDUMultiplierPipelineAlignment.
