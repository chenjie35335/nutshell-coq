From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel TLBExecution FakeCacheSourceOrigin
 FakeCacheResponseState XbarResponseSource XbarCacheResponse.
Module FakeCacheResponseSource.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem cpu choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 7240%num (lane_store view) = [::true] ->
 FakeCacheSourceOrigin.FakeCacheSourceOrigin.captured choices start xs [::false;false].
Proof.
 move=> Init Trace CPUResponse.
 have Response := XbarCacheResponse.XbarCacheResponse.cpu choices init start xs
 phase previous sample states view Init Trace CPUResponse.
 have [State _] := FakeCacheResponseState.FakeCacheResponseState.actual choices init start xs
 phase previous sample states view Init Trace Response.
 have Busy : is_zero (Store.acc 3436%num (lane_store view)) = false by rewrite State.
 have Origin := FakeCacheSourceOrigin.FakeCacheSourceOrigin.observed choices init start xs
 phase previous sample states view Init Trace Busy.
 have [Source _] := XbarResponseSource.XbarResponseSource.actual choices init start xs
 phase previous sample states view Init Trace CPUResponse.
 by rewrite Source in Origin.
Qed.
Print Assumptions cpu.
End FakeCacheResponseSource.
