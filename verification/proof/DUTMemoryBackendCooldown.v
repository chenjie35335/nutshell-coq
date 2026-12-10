From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryCacheCooldown DUTMemoryBackendCacheConsumption DUTMemoryBackendCacheResponse DUTMemoryCacheTransition DUTMemoryCacheStateFrame ParameterizedRFTransitionCone.
Module DUTMemoryBackendCooldown.
Lemma cache_response_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Zero.
 have Formula:=DUTMemoryBackendCacheResponse.DUTMemoryBackendCacheResponse.response_formula view.
 rewrite Formula ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 case:(UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 destruct(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|b rest];first reflexivity.
 rewrite is_zero_cons in Zero. move/andP:Zero=>[/eqP Same _]. subst b. by rewrite low_cons low0.
Qed.
Theorem backend_consumed_cooldown choices pp p0 p1 p2 p3 older ip sp i0 s0 i1 s1 i2 s2 i3 s3
 (vp:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pp older ip sp)
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 sp i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p3 s2 i3 s3) :
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store v2))=true /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store v3))=true.
Proof.
 move=> Active.
 have Width:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_width_three vp.
 have Carry:=DUTMemoryCacheStateFrame.DUTMemoryCacheStateFrame.current_carry choices pp p0 older ip sp i0 s0 vp v0 DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.CacheState.
 cbn[DUTMemoryCacheStateBindings.DUTMemoryCacheStateBindings.reg]in Carry.
 have Size:size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=3 by rewrite Carry.
 have Fire:=DUTMemoryBackendCacheConsumption.DUTMemoryBackendCacheConsumption.backend_response_consumed v0 Active.
 have [One[Two Three]]:=DUTMemoryCacheCooldown.DUTMemoryCacheCooldown.consumed_cooldown choices p0 p1 p2 p3 sp i0 s0 i1 s1 i2 s2 i3 s3 v0 v1 v2 v3 Size Fire.
 split;first exact(cache_response_zero v1 One).
 split;first exact(cache_response_zero v2 Two). exact(cache_response_zero v3 Three).
Qed.
Print Assumptions backend_consumed_cooldown.
End DUTMemoryBackendCooldown.
