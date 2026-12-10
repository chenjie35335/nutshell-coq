From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require NutCoreValidIfTypeTable TypeFlowCertificates ActualSelectedNodeEquations.
Module ReferenceInstructionNormalizationBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_22791;lo_module_0_stmt_22792;lo_module_0_stmt_22793;lo_module_0_stmt_22794;lo_module_0_stmt_22795;lo_module_0_stmt_22796;lo_module_0_stmt_22797;lo_module_0_stmt_22798;lo_module_0_stmt_22944;lo_module_0_stmt_22945;lo_module_0_stmt_22946;lo_module_0_stmt_22947;lo_module_0_stmt_22948;lo_module_0_stmt_22949;lo_module_0_stmt_54601;lo_module_0_stmt_54679;lo_module_0_stmt_54667].
Definition positions : seq nat := [::22791;22792;22793;22794;22795;22796;22797;22798;22944;22945;22946;22947;22948;22949;54601;54679;54667].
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
Definition wires : seq (VarOrder.T*fgtyp) := [::(9773%num,Fuint 32);(9626%num,Fuint 2);(9650%num,Fuint 64)].
Definition checked_wires := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>all (fun field=>TE.find field.1 table == Some field.2) wires | None=>false end.
Lemma canonical_wires : checked_wires=true.
Proof. vm_compute. reflexivity. Qed.

Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_22791;lo_module_0_stmt_22792;lo_module_0_stmt_22793;lo_module_0_stmt_22794;lo_module_0_stmt_22795;lo_module_0_stmt_22796;lo_module_0_stmt_22797;lo_module_0_stmt_22798;lo_module_0_stmt_22944;lo_module_0_stmt_22945;lo_module_0_stmt_22946;lo_module_0_stmt_22947;lo_module_0_stmt_22948;lo_module_0_stmt_22949].
Lemma source_nodes : all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_pending st : List.In st nodes -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Member. apply pending. unfold nodes in Member. unfold statements. cbn [List.In] in Member |- *; tauto. Qed.
Definition frontier := wires.
Definition targets1 : seq VarOrder.T := [::(41360%num);(41359%num);(34920%num);(41235%num);(41234%num);(41233%num)].
Lemma cert1 : TypeFlowCertificates.check_type_targets targets1 (Fuint 1)
 (TypeFlowCertificates.propagate_node_types nodes (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets2 : seq VarOrder.T := [::(14667%num)].
Lemma cert2 : TypeFlowCertificates.check_type_targets targets2 (Fuint 2)
 (TypeFlowCertificates.propagate_node_types nodes (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets4 : seq VarOrder.T := [::(41362%num);(41361%num)].
Lemma cert4 : TypeFlowCertificates.check_type_targets targets4 (Fuint 4)
 (TypeFlowCertificates.propagate_node_types nodes (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets32 : seq VarOrder.T := [::(41232%num);(41231%num);(14936%num)].
Lemma cert32 : TypeFlowCertificates.check_type_targets targets32 (Fuint 32)
 (TypeFlowCertificates.propagate_node_types nodes (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets64 : seq VarOrder.T := [::(14638%num);(35012%num)].
Lemma cert64 : TypeFlowCertificates.check_type_targets targets64 (Fuint 64)
 (TypeFlowCertificates.propagate_node_types nodes (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceInstructionNormalizationBindings.
