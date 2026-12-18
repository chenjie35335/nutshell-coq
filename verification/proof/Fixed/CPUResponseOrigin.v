From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel TLBExecution FakeCacheSourceOrigin
 FakeCacheResponseSource XbarResponsePort.
Module CPUResponseOrigin.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem accepted choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 1068%num (lane_store view) = [::true] ->
 FakeCacheSourceOrigin.FakeCacheSourceOrigin.captured choices start xs [::false;false].
Proof.
 move=> Init Trace Response.
 have Inner := XbarResponsePort.XbarResponsePort.cpu choices init start xs
 phase previous sample states view Init Trace Response.
 exact (FakeCacheResponseSource.FakeCacheResponseSource.cpu choices init start xs
 phase previous sample states view Init Trace Inner).
Qed.
Print Assumptions accepted.
End CPUResponseOrigin.
