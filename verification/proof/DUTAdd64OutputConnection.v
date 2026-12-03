From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership.
Definition add64_output_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_17349].
Definition add64_output_connection_positions : seq nat := [::17349].
Lemma add64_output_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) add64_output_connection_positions = add64_output_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_output_connection_bounds : all (fun i => i < size lo_module_0_stmts) add64_output_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_output_connection_filter : all x0_pending_filter add64_output_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma add64_output_connection_member st : List.In st add64_output_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- add64_output_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ add64_output_connection_bounds Member).
Qed.
Lemma add64_output_connection_pending st : List.In st add64_output_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (add64_output_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ add64_output_connection_filter Member).
Qed.
Print Assumptions add64_output_connection_pending.
