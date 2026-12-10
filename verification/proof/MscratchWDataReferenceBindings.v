From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MscratchWDataReferenceBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_24367;lo_module_0_stmt_24431;lo_module_0_stmt_44445;lo_module_0_stmt_44446;lo_module_0_stmt_44447;lo_module_0_stmt_44448;lo_module_0_stmt_44719;lo_module_0_stmt_44720;lo_module_0_stmt_44721;lo_module_0_stmt_44729;lo_module_0_stmt_45000;lo_module_0_stmt_45001;lo_module_0_stmt_45002;lo_module_0_stmt_45003;lo_module_0_stmt_45274;lo_module_0_stmt_45275;lo_module_0_stmt_45276;lo_module_0_stmt_46038].
Definition positions : seq nat := [::24367;24431;44445;44446;44447;44448;44719;44720;44721;44729;45000;45001;45002;45003;45274;45275;45276;46038].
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
End MscratchWDataReferenceBindings.
