From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 LSUNoRequestRoute MemoryRequestZero MemoryReportReadAdvance.
Module MemoryReportReadHold.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem waiting choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 2%num (lane_store view)) = true ->
 is_zero (Store.acc 1808%num (lane_store view)) = true ->
 Store.acc 80458%num (lane_store view) = [::false;true] ->
 Store.acc 13%num (lane_store view) = [::true] ->
 Store.acc 13%num (C.next_registers (view_state view)) = [::true].
Proof.
 move=> Init Trace Normal NoResponse State Saved.
 have BusZero := LSUNoRequestRoute.LSUNoRequestRoute.waiting view State.
 have Quiet : is_zero (Store.acc 105%num (lane_store view)) = true by rewrite BusZero.
 have [_ NoWrite] := MemoryRequestZero.MemoryRequestZero.requests view Quiet.
 exact (MemoryReportReadAdvance.MemoryReportReadAdvance.advance
 choices init start xs phase previous sample states view Init Trace Normal NoResponse
 (or_intror (conj Saved NoWrite))).
Qed.
Print Assumptions waiting.
End MemoryReportReadHold.
