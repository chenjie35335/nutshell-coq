From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates.
Module ReferenceMULHSUActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_43039;lo_module_0_stmt_43040;lo_module_0_stmt_43041;lo_module_0_stmt_43042;lo_module_0_stmt_43043;lo_module_0_stmt_43044;lo_module_0_stmt_43045;lo_module_0_stmt_43046;lo_module_0_stmt_43047;lo_module_0_stmt_43048].
Definition positions : seq nat := [::43039;43040;43041;43042;43043;43044;43045;43046;43047;43048].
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
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.

Lemma source_nodes : all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceMULHSUActualBindings.
