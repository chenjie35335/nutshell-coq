From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTLSURequestOwnerBindings.
Module DUTLSURequestOwnerTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_17879;lo_module_0_stmt_17852;lo_module_0_stmt_17853;lo_module_0_stmt_17883;lo_module_0_stmt_17884;lo_module_0_stmt_17894;lo_module_0_stmt_17908;lo_module_0_stmt_17921;lo_module_0_stmt_17931;lo_module_0_stmt_17946;lo_module_0_stmt_17961;lo_module_0_stmt_17976;lo_module_0_stmt_17984;lo_module_0_stmt_17992;lo_module_0_stmt_18000;lo_module_0_stmt_18009;lo_module_0_stmt_18019;lo_module_0_stmt_18029;lo_module_0_stmt_17574;lo_module_0_stmt_17575;lo_module_0_stmt_17576;lo_module_0_stmt_17577;lo_module_0_stmt_17578;lo_module_0_stmt_17579].
Definition targets : seq VarOrder.T := [::44911%num;45171%num;45145%num;45151%num;45029%num;44910%num;45043%num;45056%num;45067%num;45080%num;45092%num;45090%num;45077%num;45064%num;45054%num;45042%num;45028%num;44958%num;45431%num;45430%num;45429%num;45428%num;45427%num;45255%num].
Lemma type_certificate : check_type_targets targets (Fuint 1)
 (propagate_node_types nodes (frontier_type_table NutProof.DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type; cbn [NutProof.DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements.
 { change (List.In st (nodes ++ [::lo_module_0_stmt_18099])). apply List.in_or_app. left. exact Member. }
 have Pending:=NutProof.DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound NutProof.DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires nodes targets (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End DUTLSURequestOwnerTypes.
