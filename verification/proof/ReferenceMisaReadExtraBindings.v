From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates.
Module ReferenceMisaReadExtraBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_44193;lo_module_0_stmt_44194;lo_module_0_stmt_44195;lo_module_0_stmt_44196;lo_module_0_stmt_44197;lo_module_0_stmt_44198;lo_module_0_stmt_44281;lo_module_0_stmt_44282;lo_module_0_stmt_44284;lo_module_0_stmt_44286;lo_module_0_stmt_44288;lo_module_0_stmt_44290;lo_module_0_stmt_44380;lo_module_0_stmt_44382;lo_module_0_stmt_44384;lo_module_0_stmt_44386;lo_module_0_stmt_44388;lo_module_0_stmt_44390].
Definition positions : seq nat := [::44193;44194;44195;44196;44197;44198;44281;44282;44284;44286;44288;44290;44380;44382;44384;44386;44388;44390].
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
Lemma source_nodes : all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceMisaReadExtraBindings.
