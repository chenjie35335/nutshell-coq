From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTMemoryReportRequestBindings.
Module DUTMemoryReportRequestTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_63815;lo_module_0_stmt_63816;lo_module_0_stmt_63830;lo_module_0_stmt_63831;lo_module_0_stmt_63832;lo_module_0_stmt_63833;lo_module_0_stmt_63834;lo_module_0_stmt_63835].
Definition targets : seq VarOrder.T := [::1860%num;1852%num;1850%num;1848%num;1849%num;1847%num;1846%num;1835%num].
Lemma type_certificate : check_type_targets targets (Fuint 1)
 (propagate_node_types nodes (frontier_type_table NutProof.DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wire_type; cbn [NutProof.DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.statements.
 { exact Member. }
 have Pending:=NutProof.DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound NutProof.DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wires nodes targets (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End DUTMemoryReportRequestTypes.
