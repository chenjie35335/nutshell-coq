From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel TLBExecution ActualEdgeSnapshot
 FakeCacheNotReady XbarSourceNoFire XbarSourceStep XbarCacheReset.
Module FakeCacheSourceHold.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Theorem pending choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 271%num (lane_store view)) = true ->
 is_zero (Store.acc 3436%num (lane_store view)) = false ->
 Store.acc 7196%num (C.next_registers (view_state view)) = Store.acc 7196%num (lane_store view).
Proof.
 move=> Init Trace Normal Busy.
 have Ready := FakeCacheNotReady.FakeCacheNotReady.actual choices init start xs
 phase previous sample states view Init Trace Busy.
 have Zero : is_zero (Store.acc 213%num (lane_store view)) = true.
 { by rewrite Ready. }
 have Quiet := XbarSourceNoFire.XbarSourceNoFire.blocked view Zero.
 exact (XbarSourceStep.XbarSourceStep.actual_hold choices init start xs
 phase previous sample states view Init Trace Normal Quiet).
Qed.
Theorem cache_pending choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 59%num (lane_store view)) = true ->
 is_zero (Store.acc 3436%num (lane_store view)) = false ->
 Store.acc 7196%num (C.next_registers (view_state view)) = Store.acc 7196%num (lane_store view).
Proof.
 move=> Init Trace Normal Busy.
 have Reset := XbarCacheReset.XbarCacheReset.equal view.
 have NormalX := Logic.eq_trans (f_equal is_zero Reset) Normal.
 exact (pending choices init start xs phase previous sample states view Init Trace NormalX Busy).
Qed.
Print Assumptions cache_pending.
Print Assumptions pending.
End FakeCacheSourceHold.
