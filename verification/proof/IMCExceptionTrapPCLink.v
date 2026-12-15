From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require PCPipelineObservation PCSignExtensionArithmetic.
From NutProof Require IMCExceptionTrapPayload IMCExceptionTrapNext.
Module IMCExceptionTrapPCLink.
Import ActualRegisterLane.ActualRegisterLane.
Import ActualFlatEdgeView.ActualFlatEdgeView.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionTrapPayload.IMCExceptionTrapPayload.
Import IMCExceptionTrapNext.IMCExceptionTrapNext.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.

Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (checker:edge_view choices p2 s1 i2 s2).
Local Notation d := (lane_store ex).
Local Notation c := (lane_store checker).
Local Notation dn := (LoCircuit.LoCircuit.next_registers (view_state ex)).

(* The CSR consumes the same 39-bit value as the WB PC capture. *)
Lemma ex_pc :
 low 39 (Store.acc 8007%num d)=low 39 (Store.acc 7676%num d).
Proof.
 have Field:=WBUPCContract.WBUPCContract.pc_type ex 8316%num ltac:(right;by left).
 have Alias:=lane_reference_connection ex 8316%num 8007%num 39
   ltac:(apply PCPipelineObservation.PCPipelineObservation.control_equation_pending;right;by left) Field.
 rewrite (PCPipelineObservation.PCPipelineObservation.ex_pc_output choices p0 older i0 s0 ex)
   !fit_uint_low in Alias. exact(Logic.eq_sym Alias).
Qed.

Theorem captured_payload :
 is_zero (Store.acc 8256%num d)=false ->
 Store.acc 42794%num d=Store.acc 8601%num c.
Proof.
 move=>Capture.
 rewrite (epc_payload ex) ex_pc
   (PCPipelineObservation.PCPipelineObservation.ex_pc_to_checker_three_views
     choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 ex wb checker Capture) fit_uint_low.
 exact(Logic.eq_sym (PCSignExtensionArithmetic.PCSignExtensionArithmetic.normalized_extension_is_sext
    (low 39 (Store.acc 7676%num d)) (size_low _ _))).
Qed.

(* The equality needed for original assertion 33 at a trap collapses to
   the PC45 comparison at this same checker's edge, after the reference
   machine_entry theorem supplies the reference PC and its next MEPC. *)
Theorem captured_mepc :
 is_zero (Store.acc 8256%num d)=false ->
 is_zero (Store.acc 41544%num d)=true -> is_zero (Store.acc 42680%num d)=false ->
 is_zero (Store.acc 42784%num d)=true -> Store.acc 42657%num d=[::false] ->
 Store.acc 41885%num dn=low 64 (Store.acc 8601%num c).
Proof.
 move=>Capture Reset Trap Machine Irq.
 by rewrite (proj1 (machine_registers ex Reset Trap Machine Irq)) (captured_payload Capture).
Qed.
End Actual.
Print Assumptions captured_payload.
Print Assumptions captured_mepc.
End IMCExceptionTrapPCLink.
