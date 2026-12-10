From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module CSRExceptionIssueAliasesBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16602;lo_module_0_stmt_16601;lo_module_0_stmt_16600;lo_module_0_stmt_16599;lo_module_0_stmt_16598;lo_module_0_stmt_16597;lo_module_0_stmt_16596;lo_module_0_stmt_16595;lo_module_0_stmt_16594;lo_module_0_stmt_16593;lo_module_0_stmt_16592;lo_module_0_stmt_16591;lo_module_0_stmt_16590;lo_module_0_stmt_16589;lo_module_0_stmt_16588;lo_module_0_stmt_16587].
Definition positions:seq nat := [::16602;16601;16600;16599;16598;16597;16596;16595;16594;16593;16592;16591;16590;16589;16588;16587].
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
Print Assumptions pending.
End CSRExceptionIssueAliasesBindings.
