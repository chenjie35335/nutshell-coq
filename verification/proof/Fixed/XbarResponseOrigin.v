From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel TLBExecution FakeCacheSourceOrigin
 FakeCacheResponseState XbarResponseTags XbarCacheResponse.
Module XbarResponseOrigin.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem accepted client choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc (XbarTags.XbarTags.response_id client) (lane_store view)=[::true] ->
 FakeCacheSourceOrigin.FakeCacheSourceOrigin.captured choices start xs (XbarTags.XbarTags.word client).
Proof.
 move=> Init Trace Response.
 have[Source Inner]:=XbarResponseTags.XbarResponseTags.actual client choices init start xs phase previous sample states view Init Trace Response.
 have CacheResponse:=XbarCacheResponse.XbarCacheResponse.relay view Inner.
 have[State _]:=FakeCacheResponseState.FakeCacheResponseState.actual choices init start xs phase previous sample states view Init Trace CacheResponse.
 have Busy:is_zero(Store.acc 3436%num(lane_store view))=false by rewrite State.
 have Origin:=FakeCacheSourceOrigin.FakeCacheSourceOrigin.observed choices init start xs phase previous sample states view Init Trace Busy.
 by rewrite Source in Origin.
Qed.
Print Assumptions accepted.
End XbarResponseOrigin.
