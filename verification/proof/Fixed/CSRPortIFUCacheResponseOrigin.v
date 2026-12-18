From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 CSRPortIFUCacheResponseState CSRPortIFUCacheRequestOrigin.
Module CSRPortIFUCacheResponseOrigin.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem prior_request choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 5596%num (lane_store view) = [::true] ->
 CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin.captured choices start xs.
Proof.
 move=> Init Trace Live.
 have [State Flush] := CSRPortIFUCacheResponseState.CSRPortIFUCacheResponseState.actual
 choices init start xs phase previous sample states view Init Trace Live.
 have Busy : is_zero (Store.acc 5591%num (lane_store view)) = false by rewrite State.
 exact (CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin.observed
 choices init start xs phase previous sample states view Init Trace Busy).
Qed.
Print Assumptions prior_request.
End CSRPortIFUCacheResponseOrigin.
