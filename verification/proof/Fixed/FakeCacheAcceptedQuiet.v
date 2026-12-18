From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel TLBExecution FakeCacheResponseState FakeCacheNotReady FakeCacheAccepted XbarCacheResponse XbarResponsePort.
Module FakeCacheAcceptedQuiet.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem ready choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero(Store.acc 213%num(lane_store view))=false ->
 Store.acc 1068%num(lane_store view)<>[::true].
Proof.
 move=> Init Trace Ready Response.
 have Inner:=XbarResponsePort.XbarResponsePort.cpu choices init start xs phase previous sample states view Init Trace Response.
 have CacheResponse:=XbarCacheResponse.XbarCacheResponse.cpu choices init start xs phase previous sample states view Init Trace Inner.
 have[State _]:=FakeCacheResponseState.FakeCacheResponseState.actual choices init start xs phase previous sample states view Init Trace CacheResponse.
 have Busy:is_zero(Store.acc 3436%num(lane_store view))=false by rewrite State.
 have Blocked:=FakeCacheNotReady.FakeCacheNotReady.actual choices init start xs phase previous sample states view Init Trace Busy.
 rewrite Blocked in Ready. discriminate Ready.
Qed.
Theorem accepted choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 3515%num(lane_store view)=[::true] ->
 Store.acc 1068%num(lane_store view)<>[::true].
Proof.
 move=> Init Trace Accepted.
 have[Ready _]:=FakeCacheAccepted.FakeCacheAccepted.handshake view Accepted.
 exact(ready choices init start xs phase previous sample states view Init Trace Ready).
Qed.
Print Assumptions ready.
Print Assumptions accepted.
End FakeCacheAcceptedQuiet.
