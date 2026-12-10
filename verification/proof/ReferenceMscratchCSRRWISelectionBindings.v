From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require TypeFlowCertificates ActualSelectedNodeEquations NutCoreValidIfTypeTable.
Module ReferenceMscratchCSRRWISelectionBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_22947;lo_module_0_stmt_22948;lo_module_0_stmt_22949;lo_module_0_stmt_23790;lo_module_0_stmt_23791;lo_module_0_stmt_23794;lo_module_0_stmt_23795;lo_module_0_stmt_23798;lo_module_0_stmt_23799;lo_module_0_stmt_29370;lo_module_0_stmt_29371;lo_module_0_stmt_29372;lo_module_0_stmt_29373;lo_module_0_stmt_29374;lo_module_0_stmt_48823].
Definition positions : seq nat := [::22947;22948;22949;23790;23791;23794;23795;23798;23799;29370;29371;29372;29373;29374;48823].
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
Definition frontier : seq (VarOrder.T*fgtyp) := [::(9773%num,Fuint 32)].
Definition targets1 : seq VarOrder.T := [::(15276%num);(16207%num);(17133%num);(35644%num);(35643%num);(35573%num);(17251%num);(17630%num)].
Lemma cert1 : TypeFlowCertificates.check_type_targets targets1 (Fuint 1)
 (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets2 : seq VarOrder.T := [::(35645%num)].
Lemma cert2 : TypeFlowCertificates.check_type_targets targets2 (Fuint 2)
 (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets32 : seq VarOrder.T := [::(41232%num);(41231%num);(14936%num);(40510%num);(40509%num);(40508%num);(9773%num)].
Lemma cert32 : TypeFlowCertificates.check_type_targets targets32 (Fuint 32)
 (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition checked_wire := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
|Some table=>TE.find (9773%num) table == Some (Fuint 32)|None=>false end.
Lemma canonical_wire : checked_wire=true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceMscratchCSRRWISelectionBindings.
