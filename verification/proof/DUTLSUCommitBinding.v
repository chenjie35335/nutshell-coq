From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module DUTLSUCommitBinding.

Lemma selected_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) [::21818] = [::lo_module_0_stmt_21818].
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun i=>i<size lo_module_0_stmts) [::21818] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter : all x0_pending_filter [::lo_module_0_stmt_21818] = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma commit_pending : List.In lo_module_0_stmt_21818 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 have Member : List.In lo_module_0_stmt_21818 [::lo_module_0_stmt_21818] by left.
 unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Member' := Member. rewrite <- selected_slice in Member'.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts [::21818]).
   + intros i In. exact (OX_N.all_list_member _ _ _ _ selected_bounds In).
   + exact Member'.
 - exact (OX_N.all_list_member _ _ _ _ selected_filter Member).
Qed.
Print Assumptions commit_pending.
End DUTLSUCommitBinding.
