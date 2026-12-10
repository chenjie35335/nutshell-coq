From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates.
Module ReferenceREMWActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_43796;lo_module_0_stmt_43797;lo_module_0_stmt_43798;lo_module_0_stmt_43799;lo_module_0_stmt_43800;lo_module_0_stmt_43801;lo_module_0_stmt_43802;lo_module_0_stmt_43803;lo_module_0_stmt_43804;lo_module_0_stmt_43805;lo_module_0_stmt_43806;lo_module_0_stmt_43807;lo_module_0_stmt_43808;lo_module_0_stmt_43809;lo_module_0_stmt_43810;lo_module_0_stmt_43811;lo_module_0_stmt_43812;lo_module_0_stmt_43813;lo_module_0_stmt_43814;lo_module_0_stmt_43815;lo_module_0_stmt_43816;lo_module_0_stmt_43817;lo_module_0_stmt_43818].
Definition positions : seq nat := [::43796;43797;43798;43799;43800;43801;43802;43803;43804;43805;43806;43807;43808;43809;43810;43811;43812;43813;43814;43815;43816;43817;43818].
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
End ReferenceREMWActualBindings.
