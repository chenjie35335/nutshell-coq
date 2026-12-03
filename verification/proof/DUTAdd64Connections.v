From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership.
Definition add64_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_21897;lo_module_0_stmt_21898;lo_module_0_stmt_21899].
Definition add64_connection_positions : seq nat := [::21897;21898;21899].
Lemma add64_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) add64_connection_positions = add64_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_connection_bounds : all (fun i => i < size lo_module_0_stmts) add64_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_connection_filter : all x0_pending_filter add64_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma add64_connection_member st : List.In st add64_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- add64_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ add64_connection_bounds Member).
Qed.
Lemma add64_connection_pending st : List.In st add64_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (add64_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ add64_connection_filter Member).
Qed.
Lemma add64_connection_width choices phase path types store sink body width :
 OX_X.final_connection_equation choices phase path types store sink body ->
 TE.vtyp sink types = Fuint width -> size (Store.acc sink store) = width.
Proof.
 move=> [word [_ Value]] Typ. rewrite Value Typ dut_fit_uint_low. exact (size_low _ _).
Qed.
Print Assumptions add64_connection_pending.
Print Assumptions add64_connection_width.
