From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require DUTTrapRedirect JumpRedirectTargetTransport MOUClearFromFU.
From NutProof Require IMCExceptionTrapSelect.
Module IMCExceptionTrapRedirect.
Import DUTTrapRedirect.DUTTrapRedirect.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualRegisterLane.ActualRegisterLane.
Local Opaque LoCircuit.LoCircuit.pending.
Section Actual.
Context {choices p0 p1 older i0 s0 i1 s1}
 (ex:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1).
Local Notation wires := (lane_store ex).

Theorem wb_machine_target :
 is_zero (Store.acc 8256%num wires)=false ->
 size (Store.acc 7967%num wires)=3 -> Store.acc 7967%num wires<>from_nat 3 4 ->
 is_zero (Store.acc 43136%num wires)=true ->
 Store.acc 42680%num wires=[::true] ->
 is_zero (Store.acc 42784%num wires)=true ->
 Store.acc 46586%num (lane_store wb) = low 39 (Store.acc 41897%num wires).
Proof.
 move=>Capture Width FU Satp Trap Machine.
 have [CSR Alias]:=IMCExceptionTrapSelect.IMCExceptionTrapSelect.actual_csr_target ex Satp Trap Machine.
 have MOU:=MOUClearFromFU.MOUClearFromFU.actual_clear ex Width FU.
 rewrite (JumpRedirectTargetTransport.JumpRedirectTargetTransport.captured_target_to_ifu
     choices p0 p1 older i0 s0 i1 s1 ex wb) Capture
   (JumpRedirectTargetTransport.JumpRedirectTargetTransport.actual_ex_priority ex) MOU CSR.
 change (LoCircuit.LoCircuit.fit (Fuint 39)
   (LoCircuit.LoCircuit.fit (Fuint 39) (LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc 41783%num wires)))
   = low 39 (Store.acc 41897%num wires)).
 by rewrite Alias !fit_idempotent fit_uint_low (low_low _ (leqnn 39)).
Qed.
End Actual.
Print Assumptions wb_machine_target.
End IMCExceptionTrapRedirect.
