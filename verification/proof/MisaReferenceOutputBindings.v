From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates NutCoreValidIfTypeTable.
Module MisaReferenceOutputBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_54102;lo_module_0_stmt_54103;lo_module_0_stmt_54104;lo_module_0_stmt_54105;lo_module_0_stmt_54106;lo_module_0_stmt_54107;lo_module_0_stmt_54108;lo_module_0_stmt_54109;lo_module_0_stmt_54110;lo_module_0_stmt_54111;lo_module_0_stmt_54112;lo_module_0_stmt_54113;lo_module_0_stmt_54114;lo_module_0_stmt_54115;lo_module_0_stmt_54247;lo_module_0_stmt_54248;lo_module_0_stmt_54060].
Definition positions : seq nat := [::54102;54103;54104;54105;54106;54107;54108;54109;54110;54111;54112;54113;54114;54115;54247;54248;54060].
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
Definition nodes : seq LoCircuit.LoCircuit.stmt := take 16 statements.
Lemma source_nodes : all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_pending st : List.In st nodes -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Member. apply pending. have Split:statements=nodes++drop 16 statements by rewrite /nodes cat_take_drop. rewrite Split. apply List.in_or_app. by left. Qed.
Lemma cert64 : TypeFlowCertificates.check_type_targets [::(9849%num)] (Fuint 64) (TypeFlowCertificates.propagate_node_types nodes (TypeFlowCertificates.frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
Definition checked_wire := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with | Some table=>TE.find (9848%num) table == Some (Fuint 64)|None=>false end.
Lemma canonical_wire : checked_wire=true.
Proof. vm_compute. reflexivity. Qed.
End MisaReferenceOutputBindings.
