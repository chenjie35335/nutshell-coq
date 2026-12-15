From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import LoCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel FastKeyCertificates.

Module NSC := LoCircuit.LoCircuit.



(* These parameters are the exact pending worklist and initial known keys of
   the actual flat generated module, not an externally supplied key inventory. *)
Definition nut_pending := NSC.pending lo_module_0_stmts.
Definition nut_initial_known :=
  map NSC.port_id (filter NSC.is_input lo_module_0_ports) ++
  NSC.reg_ids lo_module_0_stmts.

Lemma nut_pending_fresh_certificate :
  fresh_keys (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets nut_pending) (key_set nut_initial_known) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem nut_pending_targets_nodup :
  List.NoDup (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.pending_targets nut_pending).
Proof.
  exact (proj1 (fresh_keys_disjoint _ _ nut_pending_fresh_certificate)).
Qed.

Theorem nut_pending_targets_disjoint_initial_known :
  firrtl.LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known nut_pending nut_initial_known.
Proof.
  exact (proj2 (fresh_keys_disjoint _ _ nut_pending_fresh_certificate)).
Qed.

Print Assumptions nut_pending_fresh_certificate.
Print Assumptions nut_pending_targets_nodup.
Print Assumptions nut_pending_targets_disjoint_initial_known.
