From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTLSUFunctionWidthBindings.
Module DUTLSUFunctionWidthTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_17909;lo_module_0_stmt_17932;lo_module_0_stmt_17947;lo_module_0_stmt_17962;lo_module_0_stmt_17979;lo_module_0_stmt_17987;lo_module_0_stmt_17995;lo_module_0_stmt_18003;lo_module_0_stmt_18012;lo_module_0_stmt_18022;lo_module_0_stmt_18032].
Definition targets : seq VarOrder.T := [::45024%num;44953%num].
Lemma type_certificate : check_type_targets targets (Fuint 7)
 (propagate_node_types nodes (frontier_type_table NutProof.DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wire_type; cbn [NutProof.DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.statements.
 { change (List.In st (nodes ++ [::lo_module_0_stmt_17879;lo_module_0_stmt_18102;lo_module_0_stmt_21946])). apply List.in_or_app. left. exact Member. }
 have Pending:=NutProof.DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 apply (checked_type_targets_sound NutProof.DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wires nodes targets (Fuint 7) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End DUTLSUFunctionWidthTypes.
