From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates.
Module ReferenceDIVWActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_43616;lo_module_0_stmt_43617;lo_module_0_stmt_43618;lo_module_0_stmt_43619;lo_module_0_stmt_43620;lo_module_0_stmt_43621;lo_module_0_stmt_43622;lo_module_0_stmt_43623;lo_module_0_stmt_43624;lo_module_0_stmt_43625;lo_module_0_stmt_43626;lo_module_0_stmt_43627;lo_module_0_stmt_43628;lo_module_0_stmt_43629;lo_module_0_stmt_43630;lo_module_0_stmt_43631;lo_module_0_stmt_43632;lo_module_0_stmt_43633;lo_module_0_stmt_43634;lo_module_0_stmt_43635;lo_module_0_stmt_43636;lo_module_0_stmt_43637;lo_module_0_stmt_43638;lo_module_0_stmt_43639;lo_module_0_stmt_43640;lo_module_0_stmt_43641;lo_module_0_stmt_43642].
Definition positions : seq nat := [::43616;43617;43618;43619;43620;43621;43622;43623;43624;43625;43626;43627;43628;43629;43630;43631;43632;43633;43634;43635;43636;43637;43638;43639;43640;43641;43642].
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
End ReferenceDIVWActualBindings.
