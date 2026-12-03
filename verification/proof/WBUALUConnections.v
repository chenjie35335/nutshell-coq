From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership.
Definition wbu_alu_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_55866;lo_module_0_stmt_56465;lo_module_0_stmt_56613].
Definition wbu_alu_connection_positions : seq nat := [::55866;56465;56613].
Lemma wbu_alu_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) wbu_alu_connection_positions = wbu_alu_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma wbu_alu_connection_bounds : all (fun i => i < size lo_module_0_stmts) wbu_alu_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wbu_alu_connection_filter : all x0_pending_filter wbu_alu_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma wbu_alu_connection_member st : List.In st wbu_alu_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- wbu_alu_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ wbu_alu_connection_bounds Member).
Qed.
Lemma wbu_alu_connection_pending st : List.In st wbu_alu_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (wbu_alu_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ wbu_alu_connection_filter Member).
Qed.
Print Assumptions wbu_alu_connection_pending.
