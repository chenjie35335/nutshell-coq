From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXFunctionIssueWitness EXWBCheckerTokenStep MDUResetRefillWindow.
Module MDUResetRefillOwner.
Theorem reset_four_edges_empty choices k older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)s2 i3 s3)
 (v4:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+4)s3 i4 s4):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)1[::lo_module_0]0%num[::]s2 i3 false=Some s3 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+4)1[::lo_module_0]0%num[::]s3 i4 false=Some s4 ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 exists final_tokens final_stores,
 EXFunctionHistory.EXFunctionHistory.origin_history choices k.+4 s4 final_tokens final_stores /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token final_tokens=None.
Proof.
 move=>History E1 E2 E3 E4 Reset.
 have[origins[Packet Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k s0 tokens stores History.
 have[I1[I2 I3]]:=MDUResetRefillWindow.MDUResetRefillWindow.reset_queue_window choices k older i0 s0 i1 s1 i2 s2 i3 s3 origins v0 v1 v2 v3 Packet E1 E2 E3 Reset.
 have H1:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 History E1.
 have H2:=EXFunctionHistory.EXFunctionHistory.origin_next choices k.+1 s0 i1 s1 i2 s2 _ _ v1 v2 H1 E2.
 have H3:=EXFunctionHistory.EXFunctionHistory.origin_next choices k.+2 s1 i2 s2 i3 s3 _ _ v2 v3 H2 E3.
 have H4:=EXFunctionHistory.EXFunctionHistory.origin_next choices k.+3 s2 i3 s3 i4 s4 _ _ v3 v4 H3 E4.
 eexists. eexists. split;first exact H4.
 exact(MDUResetRefillWindow.MDUResetRefillWindow.reset_tokens_empty k _ _ _ _ tokens Reset I1 I2 I3).
Qed.
Print Assumptions reset_four_edges_empty.
End MDUResetRefillOwner.
