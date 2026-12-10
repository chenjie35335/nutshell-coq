From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MDUDividerControlBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18195;lo_module_0_stmt_18196;lo_module_0_stmt_18197;lo_module_0_stmt_18225;lo_module_0_stmt_18547;lo_module_0_stmt_18549;lo_module_0_stmt_18561;lo_module_0_stmt_18562;lo_module_0_stmt_18563;lo_module_0_stmt_18566;lo_module_0_stmt_18568;lo_module_0_stmt_18571;lo_module_0_stmt_18573;lo_module_0_stmt_18584;lo_module_0_stmt_18585;lo_module_0_stmt_18560;lo_module_0_stmt_18586;lo_module_0_stmt_18587;lo_module_0_stmt_18703;lo_module_0_stmt_18704].
Definition positions : seq nat := [::18195;18196;18197;18225;18547;18549;18561;18562;18563;18566;18568;18571;18573;18584;18585;18560;18586;18587;18703;18704].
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
End MDUDividerControlBindings.
