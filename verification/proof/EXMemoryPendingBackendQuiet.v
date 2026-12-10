From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryBackendRequestClient EXMemoryRequestPipelineTrace.
Module EXMemoryPendingBackendQuiet.
Theorem no_cpu_credit_backend_false q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 ~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache ->
 Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> History NoCPU.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Zero:is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Active:(is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have[c[At[Witness[Fire Chosen]]]]:=EXMemoryBackendRequestClient.EXMemoryBackendRequestClient.backend_has_same_request_client q choices k states tokens stores entry labels cache phase previous inputs view Cache Active.
   apply False_rect. apply NoCPU. exists c. split;[exact At|exact Chosen]. }
 have Formula:=DUTMemoryBackendCacheResponse.DUTMemoryBackendCacheResponse.response_formula view.
 have Width:size(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Formula ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 exact(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.zero_one _ Width Zero).
Qed.
Print Assumptions no_cpu_credit_backend_false.
End EXMemoryPendingBackendQuiet.
