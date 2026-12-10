From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates.
Module ReferenceDIVActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_43194;lo_module_0_stmt_43195;lo_module_0_stmt_43196;lo_module_0_stmt_43197;lo_module_0_stmt_43198;lo_module_0_stmt_43199;lo_module_0_stmt_43200;lo_module_0_stmt_43201;lo_module_0_stmt_43202;lo_module_0_stmt_43203;lo_module_0_stmt_43204;lo_module_0_stmt_43205;lo_module_0_stmt_43206;lo_module_0_stmt_43207;lo_module_0_stmt_43208;lo_module_0_stmt_43209;lo_module_0_stmt_43210;lo_module_0_stmt_43211;lo_module_0_stmt_43212;lo_module_0_stmt_43213;lo_module_0_stmt_43214;lo_module_0_stmt_43215;lo_module_0_stmt_43216;lo_module_0_stmt_43217].
Definition positions : seq nat := [::43194;43195;43196;43197;43198;43199;43200;43201;43202;43203;43204;43205;43206;43207;43208;43209;43210;43211;43212;43213;43214;43215;43216;43217].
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
End ReferenceDIVActualBindings.
