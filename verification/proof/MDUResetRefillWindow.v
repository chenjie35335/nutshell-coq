From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUResetFrontendWarmup MDUResetQueueEpoch DUTQueuePacketOriginHistory EXWBCheckerTokenStep.
Module MDUResetRefillWindow.
Theorem reset_queue_window choices k older i0 s0 i1 s1 i2 s2 i3 s3 origins
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)s2 i3 s3):
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k s0 origins ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)1[::lo_module_0]0%num[::]s2 i3 false=Some s3 ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true /\
 is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store v2))=true /\
 is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store v3))=true.
Proof.
 move=>History E1 E2 E3 Reset.
 have H1:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_next choices k older i0 s0 i1 s1 origins v0 v1 History E1.
 have H2:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_next choices k.+1 s0 i1 s1 i2 s2 _ v1 v2 H1 E2.
 have H3:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_next choices k.+2 s1 i2 s2 i3 s3 _ v2 v3 H2 E3.
 have C1:=MDUResetQueueEpoch.MDUResetQueueEpoch.actual_reset_clears v0 k origins Reset.
 have[I1 I2]:=MDUResetFrontendWarmup.MDUResetFrontendWarmup.reset_two_idu_bubbles choices (LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)older i0 s0 i1 s1 i2 s2 v0 v1 v2 Reset.
 have C2:=MDUResetQueueEpoch.MDUResetQueueEpoch.invalid_preserves_clear _ _ _ _ _ _ v1 H1 I1 C1.
 have C3:=MDUResetQueueEpoch.MDUResetQueueEpoch.invalid_preserves_clear _ _ _ _ _ _ v2 H2 I2 C2.
 split;first exact(MDUResetQueueEpoch.MDUResetQueueEpoch.clear_disables_issue _ _ _ _ _ _ v1 H1 C1).
 split;[exact(MDUResetQueueEpoch.MDUResetQueueEpoch.clear_disables_issue _ _ _ _ _ _ v2 H2 C2)|exact(MDUResetQueueEpoch.MDUResetQueueEpoch.clear_disables_issue _ _ _ _ _ _ v3 H3 C3)].
Qed.
Lemma empty_no_issue k store tokens:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=None ->
 is_zero(Store.acc 8324%num store)=true ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store tokens)=None.
Proof.
 move=>Empty Issue. unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]. rewrite Issue Empty.
 by destruct(is_zero(Store.acc 1297%num store)),(is_zero(Store.acc 8381%num store)),(is_zero(Store.acc 8256%num store)).
Qed.
Theorem reset_tokens_empty k store0 store1 store2 store3 tokens:
 is_zero(Store.acc 1297%num store0)=false ->
 is_zero(Store.acc 8324%num store1)=true ->
 is_zero(Store.acc 8324%num store2)=true ->
 is_zero(Store.acc 8324%num store3)=true ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+3 store3
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+2 store2
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1 store1
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k store0 tokens))))=None.
Proof.
 move=>Reset I1 I2 I3.
 apply empty_no_issue;last exact I3.
 apply empty_no_issue;last exact I2.
 apply empty_no_issue;last exact I1.
 by rewrite /EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens /EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token Reset.
Qed.
Print Assumptions reset_tokens_empty.
Print Assumptions reset_queue_window.
Print Assumptions empty_no_issue.
End MDUResetRefillWindow.
