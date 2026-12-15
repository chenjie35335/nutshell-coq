From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module CSRMscratchLocalIllegalBindings.
Definition permission_nodes:seq LoCircuit.LoCircuit.stmt :=[::lo_module_0_stmt_19323;lo_module_0_stmt_19324;lo_module_0_stmt_19325;lo_module_0_stmt_19327;lo_module_0_stmt_19328].
Definition illegal_nodes:seq LoCircuit.LoCircuit.stmt :=[::lo_module_0_stmt_20102;lo_module_0_stmt_20103;lo_module_0_stmt_20104;lo_module_0_stmt_20106].
Definition config_node:seq LoCircuit.LoCircuit.stmt :=[::lo_module_0_stmt_20105].
Definition statements:seq LoCircuit.LoCircuit.stmt :=permission_nodes++illegal_nodes++config_node.
Definition positions:seq nat :=[::19323;19324;19325;19327;19328;20102;20103;20104;20106;20105].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Lemma permission_pending st:List.In st permission_nodes -> List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>M. apply pending. unfold statements. apply List.in_or_app;left;exact M. Qed.
Lemma illegal_pending st:List.In st illegal_nodes -> List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>M. apply pending. unfold statements. apply List.in_or_app;right. apply List.in_or_app;left;exact M. Qed.
Lemma config_pending st:List.In st config_node -> List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>M. apply pending. unfold statements. apply List.in_or_app;right. apply List.in_or_app;right;exact M. Qed.
Print Assumptions pending.
End CSRMscratchLocalIllegalBindings.
