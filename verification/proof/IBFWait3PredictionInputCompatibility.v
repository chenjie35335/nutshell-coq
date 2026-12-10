From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IBFWaitingPredictionValues FetchQueuePNPCFields.
Module IBFWait3PredictionInputCompatibility.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=FetchQueuePNPCFields.FetchQueuePNPCFields.
Theorem actual_iff{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(A.lane_store view)=from_nat 2 3 ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 (Store.acc 51298%num(A.lane_store view)=Store.acc 46564%num(A.lane_store view) <->
 low 39(Store.acc 51286%num(A.lane_store view))=low 39(Store.acc 46564%num(A.lane_store view))).
Proof.
 move=>State Mask.
 have Prediction:=IBFWaitingPredictionValues.IBFWaitingPredictionValues.waiting_then_jump_prediction view State Mask.
 have Input:=A.lane_reference_connection view 46564%num 46563%num 39
 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)
 ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have Width:size(Store.acc 46564%num(A.lane_store view))= 39 by rewrite Input P.fit_uint_low size_low.
 have Normal:low 39(Store.acc 46564%num(A.lane_store view))=Store.acc 46564%num(A.lane_store view)by rewrite -Width low_size.
 by rewrite Prediction P.fit_uint_low Normal.
Qed.
Print Assumptions actual_iff.
End IBFWait3PredictionInputCompatibility.
