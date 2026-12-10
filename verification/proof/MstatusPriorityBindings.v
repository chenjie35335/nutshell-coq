From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable.
Module MstatusPriorityBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19437;lo_module_0_stmt_19516;lo_module_0_stmt_20436;lo_module_0_stmt_20562;lo_module_0_stmt_20686;lo_module_0_stmt_20842;lo_module_0_stmt_45324;lo_module_0_stmt_45331;lo_module_0_stmt_45550;lo_module_0_stmt_45557;lo_module_0_stmt_46500;lo_module_0_stmt_47419;lo_module_0_stmt_48338;lo_module_0_stmt_49265;lo_module_0_stmt_50184;lo_module_0_stmt_51103;lo_module_0_stmt_51605;lo_module_0_stmt_51687;lo_module_0_stmt_51755;lo_module_0_stmt_54116;lo_module_0_stmt_54257;lo_module_0_stmt_54065].
Definition positions : seq nat := [::19437;19516;20436;20562;20686;20842;45324;45331;45550;45557;46500;47419;48338;49265;50184;51103;51605;51687;51755;54116;54257;54065].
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
End MstatusPriorityBindings.
