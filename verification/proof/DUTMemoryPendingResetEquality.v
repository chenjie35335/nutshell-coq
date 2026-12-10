From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryCacheClientControl DUTLSUResetEquality DUTLSUSATPRoute ActualResetInputWidth.
Module DUTMemoryPendingResetEquality.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma cache_raw_fit:Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 59%num 2%num 1).
 - apply DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.control_equation_pending;cbn[DUTMemoryCacheClientBindings.DUTMemoryCacheClientBindings.control_equation_statements List.In];tauto.
 - exact(DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.type_59 view).
Qed.
Theorem cache_inner_reset:Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. by rewrite cache_raw_fit(DUTLSUResetEquality.DUTLSUResetEquality.same_reset view)(DUTLSUSATPRoute.DUTLSUSATPRoute.alias_1297 view). Qed.
Theorem cache_query_reset:Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 107%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. by rewrite cache_raw_fit(DUTLSUSATPRoute.DUTLSUSATPRoute.alias_107 view). Qed.
Theorem reached_cache_reset initial whole id:
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Reached.
 have Width:=ActualResetInputWidth.ActualResetInputWidth.reached_reset_width choices initial whole id(ActualRegisterLane.ActualRegisterLane.lane_store view)Reached.
 rewrite cache_raw_fit. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
End Actual.
Print Assumptions cache_inner_reset.
Print Assumptions cache_query_reset.
Print Assumptions reached_cache_reset.
End DUTMemoryPendingResetEquality.
