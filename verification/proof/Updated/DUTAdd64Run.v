From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import UpdatedNutCoreModel LoRunObservation.
From NutUpdated Require Import ResetExecution DUTAdd64Actual.

(* This statement is about the internal adder at the runner's actual final
   observation, including Initial when the trace contains no sampled cycle.
   Connecting the ALU function and operands to a retiring ADD/ADDI is separate. *)
Definition selected_sum (states : LoCircuit.circuit_state) :=
  exists state, LoCircuit.state_at [::] states = Some state /\
    let s := LoCircuit.current_values state in
    Store.acc (76103%num) s = from_nat 7 64 ->
    to_Zpos (low 64 (Store.acc (80994%num) s)) =
      ((to_Zpos (Store.acc (76105%num) s) +
        to_Zpos (Store.acc (76104%num) s)) mod 2 ^ 64)%Z.

Theorem generated_run_selected_sum choices inputs result :
  NutProof.UpdatedNutCoreModel.generated_lo_run choices inputs = Some result ->
  selected_sum (LoCircuit.final_state result).
Proof.
  move=> Run.
  apply (successful_run_observation choices (0%num)
    [:: NutProof.UpdatedNutCoreModel.lo_module_0] inputs result
    (fun _ states => selected_sum states)).
  - move=> phase previous sample resetting states Evaluate.
    exact (add64_actual_sum choices phase previous sample resetting states Evaluate).
  - exact (ResetExecution.generated_run_original choices inputs result Run).
Qed.
Print Assumptions generated_run_selected_sum.
