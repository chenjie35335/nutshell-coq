From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel FastLoEvaluation.

Module NWC := LoCircuit.LoCircuit.
Module NWF := LoFormalExpr.LoFormalExpr.
Module NWR := LoFormalCircuit.LoFormalCircuit.

(* An existential execution witness may select zero invalid choices.  This is
   not a restriction of the universally quantified generated assertions. *)
Definition nut_witness_choices := NWF.zero_choice_witness.
Definition nut_empty_inputs : seq (VarOrder.T * seq bits) :=
  map (fun p => (NWC.port_id p, [::])) (filter NWC.is_input lo_module_0_ports).

Definition nut_reset_input_word (p : NWC.port) : bits :=
  if NWC.port_id p == (2%num) then [::true]
  else match NWC.port_type p with Fclock => [::true] | t => NWC.zeros_of t end.
Definition nut_reset_inputs : seq (VarOrder.T * seq bits) :=
  map (fun p => (NWC.port_id p, [::nut_reset_input_word p]))
    (filter NWC.is_input lo_module_0_ports).

(* The unit argument delays execution when extracted for diagnosis.  No run is
   performed while defining or compiling these functions. *)
Definition nut_try_empty (_ : unit) : option NWC.execution :=
  NWR.run_circuit nut_witness_choices generated_lo_circuit nut_empty_inputs.
Definition nut_try_reset (_ : unit) : option NWC.execution :=
  NWR.run_circuit nut_witness_choices generated_lo_circuit nut_reset_inputs.

Lemma nut_witness_choices_well_formed : NWF.well_formed_choices nut_witness_choices.
Proof. exact NWF.zero_choice_witness_well_formed. Qed.

Lemma nut_empty_input_keys_complete :
  map fst nut_empty_inputs = map NWC.port_id (filter NWC.is_input lo_module_0_ports).
Proof. vm_compute. reflexivity. Qed.

Lemma nut_empty_input_count : NWR.input_count nut_empty_inputs = 0%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma nut_empty_input_keys_unique : uniq (map fst nut_empty_inputs) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma nut_empty_initial_sample_valid :
  NWC.valid_sample lo_module_0_ports (NWC.zero_sample lo_module_0_ports) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma nut_reset_input_count : NWR.input_count nut_reset_inputs = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma nut_reset_sample_valid :
  NWC.valid_sample lo_module_0_ports
    (map (fun kv => (fst kv, nth [::] (snd kv) 0)) nut_reset_inputs) = true.
Proof. vm_compute. reflexivity. Qed.

(* These facts establish the concrete input/choice setup only.  A theorem of
   [exists result, nut_try_empty tt = Some result] is deliberately not declared
   until a real successful computation has been kernel-checked. *)
Print Assumptions nut_witness_choices_well_formed.
Print Assumptions nut_empty_initial_sample_valid.
Print Assumptions nut_reset_sample_valid.

Definition nut_try_fast_empty (_ : unit) : option NWC.execution :=
  fast_run_circuit nut_witness_choices generated_lo_circuit nut_empty_inputs.
Definition nut_try_fast_reset (_ : unit) : option NWC.execution :=
  fast_run_circuit nut_witness_choices generated_lo_circuit nut_reset_inputs.
Lemma nut_try_fast_empty_correct : nut_try_fast_empty tt = nut_try_empty tt.
Proof. exact (fast_run_circuit_correct _ _ _). Qed.
Lemma nut_try_fast_reset_correct : nut_try_fast_reset tt = nut_try_reset tt.
Proof. exact (fast_run_circuit_correct _ _ _). Qed.

(* Native execution returned Some for empty inputs. The independent 1800s
   Coq VM attempt timed out; no successful execution lemma is asserted. *)
