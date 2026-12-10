From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates.
Module DUTComparisonNodeBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17007;lo_module_0_stmt_17008;lo_module_0_stmt_17009;lo_module_0_stmt_17010;lo_module_0_stmt_17011;lo_module_0_stmt_17028;lo_module_0_stmt_17031;lo_module_0_stmt_17032;lo_module_0_stmt_17041;lo_module_0_stmt_17042;lo_module_0_stmt_17043;lo_module_0_stmt_17044;lo_module_0_stmt_17045;lo_module_0_stmt_17046;lo_module_0_stmt_17047;lo_module_0_stmt_17048;lo_module_0_stmt_17049;lo_module_0_stmt_17050;lo_module_0_stmt_17051;lo_module_0_stmt_17052;lo_module_0_stmt_17053;lo_module_0_stmt_17054;lo_module_0_stmt_17055;lo_module_0_stmt_17061;lo_module_0_stmt_17066;lo_module_0_stmt_17139].
Definition positions : seq nat := [::17007;17008;17009;17010;17011;17028;17031;17032;17041;17042;17043;17044;17045;17046;17047;17048;17049;17050;17051;17052;17053;17054;17055;17061;17066;17139].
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
End DUTComparisonNodeBindings.
