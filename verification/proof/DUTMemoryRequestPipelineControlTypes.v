From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTMemoryRequestPipelineControlBindings.
Module DUTMemoryRequestPipelineControlTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_60212;lo_module_0_stmt_60213;lo_module_0_stmt_60214;lo_module_0_stmt_60215;lo_module_0_stmt_61402;lo_module_0_stmt_61403;lo_module_0_stmt_61404;lo_module_0_stmt_61407;lo_module_0_stmt_61408;lo_module_0_stmt_61425;lo_module_0_stmt_61439;lo_module_0_stmt_61443].
Definition targets : seq VarOrder.T := [::4954%num;4953%num;4952%num;4325%num;3733%num;3732%num;3626%num;3730%num;3729%num;3724%num;3707%num;3656%num].
Lemma type_certificate : check_type_targets targets (Fuint 1)
 (propagate_node_types nodes (frontier_type_table NutProof.DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wire_type; cbn [NutProof.DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.statements.
 { cbn[nodes List.In]in Member. cbn[NutProof.DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.statements List.In];tauto. }
 have Pending:=NutProof.DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound NutProof.DUTMemoryRequestPipelineControlBindings.DUTMemoryRequestPipelineControlBindings.wires nodes targets (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End DUTMemoryRequestPipelineControlTypes.
