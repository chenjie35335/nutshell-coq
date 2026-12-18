From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalResetProtocol.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 ActualResetEdge LSUResponseStarted MemoryReportReadStable.
Module MemoryReportReadActual.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module P := LoFormalResetProtocol.LoFormalResetProtocol.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem waiting choices inputs result start xs previous states
 (view:edge_view choices (F.Cycle (size xs)) previous (P.cycle_sample inputs (size xs)) states) :
 generated_lo_run choices inputs = Some result ->
 ProtocolRun.initial_run choices inputs start ->
 ProtocolRun.execute choices start xs previous -> size xs < R.input_count inputs ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] previous
 (P.cycle_sample inputs (size xs)) false = Some states ->
 Store.acc 80458%num (lane_store view) = [::false;true] ->
 Store.acc 80458%num (C.next_registers (view_state view)) = [::false;true] ->
 Store.acc 13%num (lane_store view) = [::true] ->
 Store.acc 13%num (C.next_registers (view_state view)) = [::true].
Proof.
 move=> Run Init Trace Bound Eval State NextState Saved.
 have Nonempty := LSUResponseStarted.LSUResponseStarted.waiting choices _ start xs
 (F.Cycle (size xs)) previous (P.cycle_sample inputs (size xs)) states view Init Trace State.
 have Positive : 0 < size xs.
 { destruct xs; first (exfalso; exact (Nonempty Logic.eq_refl)). reflexivity. }
 have Normal := ActualResetEdge.ActualResetEdge.normal choices inputs result (size xs)
 previous states view Run Bound Positive Eval.
 exact (MemoryReportReadStable.MemoryReportReadStable.waiting choices _ start xs
 (F.Cycle (size xs)) previous (P.cycle_sample inputs (size xs)) states view
 Init Trace Normal State NextState Saved).
Qed.
Print Assumptions waiting.
End MemoryReportReadActual.
