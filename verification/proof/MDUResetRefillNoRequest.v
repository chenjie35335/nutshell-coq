From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXFunctionIssueWitness EXWBCheckerTokenStep MDULaunchOwner DUTQueuePacketOriginHistory MDUResetFrontendFields MDUResetFrontendWarmup MDUResetQueueEpoch MDUResetRefillWindow MDUResetRefillOwner.
Module MDUResetRefillNoRequest.
Theorem empty_owner_no_request choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=None ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>History Empty. destruct(is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))eqn:Active;first reflexivity.
 have[owner[Slot FU]]:=MDULaunchOwner.MDULaunchOwner.actual_request_owner choices k states tokens stores previous inputs view History Active.
 rewrite Empty in Slot. discriminate Slot.
Qed.
Theorem reset_after_1_no_request choices k older i0 s0 i1 s1 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0) (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true.
Proof.
 move=>History E1 Reset.
 have H1:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 History E1.
 apply(empty_owner_no_request choices k.+1 s1 _ _ s0 i1 v1 H1).
 by rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens /EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token Reset.
Qed.
Print Assumptions reset_after_1_no_request.
Theorem reset_after_2_no_request choices k older i0 s0 i1 s1 i2 s2 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0) (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1) (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v2))=true.
Proof.
 move=>History E1 E2 Reset.
 have[origins[Packet Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k s0 tokens stores History.
 have P1:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_next choices k older i0 s0 i1 s1 origins v0 v1 Packet E1.
 have C1:=MDUResetQueueEpoch.MDUResetQueueEpoch.actual_reset_clears v0 k origins Reset.
 have I1:=MDUResetQueueEpoch.MDUResetQueueEpoch.clear_disables_issue _ _ _ _ _ _ v1 P1 C1.
 have H1:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 History E1.
 have H2:=EXFunctionHistory.EXFunctionHistory.origin_next choices k.+1 s0 i1 s1 i2 s2 _ _ v1 v2 H1 E2.
 apply(empty_owner_no_request choices k.+2 s2 _ _ s1 i2 v2 H2).
 apply MDUResetRefillWindow.MDUResetRefillWindow.empty_no_issue;last exact I1.
 by rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens /EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token Reset.
Qed.
Print Assumptions reset_after_2_no_request.
Theorem reset_after_3_no_request choices k older i0 s0 i1 s1 i2 s2 i3 s3 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0) (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1) (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2) (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)s2 i3 s3):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)1[::lo_module_0]0%num[::]s2 i3 false=Some s3 ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v3))=true.
Proof.
 move=>History E1 E2 E3 Reset.
 have[origins[Packet Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k s0 tokens stores History.
 have P1:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_next choices k older i0 s0 i1 s1 origins v0 v1 Packet E1.
 have P2:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_next choices k.+1 s0 i1 s1 i2 s2 _ v1 v2 P1 E2.
 have C1:=MDUResetQueueEpoch.MDUResetQueueEpoch.actual_reset_clears v0 k origins Reset.
 have I1:=MDUResetQueueEpoch.MDUResetQueueEpoch.clear_disables_issue _ _ _ _ _ _ v1 P1 C1.
 have[V1 B1]:=MDUResetFrontendWarmup.MDUResetFrontendWarmup.reset_following_frontend choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Reset.
 have Invalid1:=MDUResetFrontendFields.MDUResetFrontendFields.pipeline_invalid_disables_idu v1 V1.
 have C2:=MDUResetQueueEpoch.MDUResetQueueEpoch.invalid_preserves_clear _ _ _ _ _ _ v1 P1 Invalid1 C1.
 have I2:=MDUResetQueueEpoch.MDUResetQueueEpoch.clear_disables_issue _ _ _ _ _ _ v2 P2 C2.
 have H1:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 History E1.
 have H2:=EXFunctionHistory.EXFunctionHistory.origin_next choices k.+1 s0 i1 s1 i2 s2 _ _ v1 v2 H1 E2.
 have H3:=EXFunctionHistory.EXFunctionHistory.origin_next choices k.+2 s1 i2 s2 i3 s3 _ _ v2 v3 H2 E3.
 apply(empty_owner_no_request choices k.+3 s3 _ _ s2 i3 v3 H3).
 apply MDUResetRefillWindow.MDUResetRefillWindow.empty_no_issue;last exact I2.
 apply MDUResetRefillWindow.MDUResetRefillWindow.empty_no_issue;last exact I1.
 by rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens /EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token Reset.
Qed.
Print Assumptions reset_after_3_no_request.
Theorem reset_after_4_no_request choices k older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0) (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1) (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2) (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)s2 i3 s3) (v4:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+4)s3 i4 s4):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)1[::lo_module_0]0%num[::]s2 i3 false=Some s3 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+4)1[::lo_module_0]0%num[::]s3 i4 false=Some s4 ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v4))=true.
Proof.
 move=>History E1 E2 E3 E4 Reset.
 have[final_tokens[final_stores[Final Empty]]]:=MDUResetRefillOwner.MDUResetRefillOwner.reset_four_edges_empty choices k older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 tokens stores v0 v1 v2 v3 v4 History E1 E2 E3 E4 Reset.
 exact(empty_owner_no_request choices k.+4 s4 final_tokens final_stores s3 i4 v4 Final Empty).
Qed.
Print Assumptions reset_after_4_no_request.
Print Assumptions empty_owner_no_request.
End MDUResetRefillNoRequest.
