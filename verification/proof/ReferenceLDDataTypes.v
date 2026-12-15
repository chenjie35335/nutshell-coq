From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates ReferenceLDDataBindings ReferenceMemoryAddressLoadTypes.
Module ReferenceLDDataTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_37018;lo_module_0_stmt_37019;lo_module_0_stmt_37020;lo_module_0_stmt_37021;lo_module_0_stmt_37022;lo_module_0_stmt_37023;lo_module_0_stmt_37024;lo_module_0_stmt_37025;lo_module_0_stmt_37026;lo_module_0_stmt_37027;lo_module_0_stmt_32652;lo_module_0_stmt_37300;lo_module_0_stmt_37301;lo_module_0_stmt_37302;lo_module_0_stmt_37303;lo_module_0_stmt_37304;lo_module_0_stmt_37305].
Definition targets : seq VarOrder.T := [::28694%num;28692%num;28690%num;28504%num;24316%num;28505%num;28503%num;28501%num;28500%num;28499%num].
Definition frontiers_table := NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.wires ++ [::(28509%num,Fuint 64)].
Lemma type_certificate : check_type_targets targets (Fuint 64)
 (propagate_node_types nodes (frontier_type_table frontiers_table))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) frontiers_table.
Proof.
 unfold frontier_type_facts,frontiers_table,NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.wire_type; cbn [NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.wires List.In];tauto|]).
 apply List.Forall_cons.
 - apply ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.node64.
   cbn[ReferenceMemoryAddressLoadTypes.ReferenceMemoryAddressLoadTypes.targets64 List.In];tauto.
 - constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.statements.
 { cbn[nodes List.In]in Member. cbn[NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.statements List.In];tauto. }
 have Pending:=NutProof.ReferenceLDDataBindings.ReferenceLDDataBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 apply (checked_type_targets_sound frontiers_table nodes targets (Fuint 64) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End ReferenceLDDataTypes.
