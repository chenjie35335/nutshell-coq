From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates.
Module MDUMultiplierOutputSelectionBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18160;lo_module_0_stmt_18171;lo_module_0_stmt_18596;lo_module_0_stmt_18655;lo_module_0_stmt_18656;lo_module_0_stmt_18674;lo_module_0_stmt_18676;lo_module_0_stmt_18677;lo_module_0_stmt_18678;lo_module_0_stmt_18691;lo_module_0_stmt_18692;lo_module_0_stmt_18697;lo_module_0_stmt_21962].
Definition positions : seq nat := [::18160;18171;18596;18655;18656;18674;18676;18677;18678;18691;18692;18697;21962].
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

End MDUMultiplierOutputSelectionBindings.
