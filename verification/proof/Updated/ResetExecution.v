From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import LoCircuit LoFormalExpr LoFormalCircuit LoFormalResetProtocol.
From NutProof Require Import UpdatedNutCoreModel.

Module ResetExecution.
Module P := LoFormalResetProtocol.LoFormalResetProtocol.

(* The reset protocol is supplied by the generated runner, rather than an
   extra DUT assumption or a repeated endpoint premise. *)
Theorem generated_run_original choices inputs result :
  generated_lo_run choices inputs = Some result ->
  LoFormalCircuit.run_circuit choices generated_lo_circuit inputs = Some result.
Proof.
  exact (P.run_circuit_original generated_lo_reset_policy choices
    generated_lo_circuit inputs result).
Qed.

Theorem actual_reset_samples choices inputs result :
  generated_lo_run choices inputs = Some result ->
  forall k, k < LoFormalCircuit.input_count inputs ->
  LoCircuit.lookup (2%num) (P.cycle_sample inputs k) = Some [:: k == 0].
Proof.
  exact (P.startup_reset_cycle_sample (2%num) choices
    generated_lo_circuit inputs result).
Qed.
End ResetExecution.
