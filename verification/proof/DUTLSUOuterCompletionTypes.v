From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTLSUOuterCompletionBindings.
Module DUTLSUOuterCompletionTypes.


Definition nodes : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17934;lo_module_0_stmt_17949;lo_module_0_stmt_17964;lo_module_0_stmt_17982;lo_module_0_stmt_17990;lo_module_0_stmt_17998;lo_module_0_stmt_18006;lo_module_0_stmt_18015;lo_module_0_stmt_18025;lo_module_0_stmt_17874;lo_module_0_stmt_17864;lo_module_0_stmt_17865;lo_module_0_stmt_17875;lo_module_0_stmt_17889;lo_module_0_stmt_18035;lo_module_0_stmt_18039;lo_module_0_stmt_18040;lo_module_0_stmt_18041;lo_module_0_stmt_18043;lo_module_0_stmt_17879].
Definition targets : seq VarOrder.T := [::45019%num;45155%num;44996%num;44995%num;45020%num;45011%num;45014%num;45013%num;45010%num;44983%num;44911%num].
Lemma type_certificate : check_type_targets targets (Fuint 1)
 (propagate_node_types nodes (frontier_type_table NutProof.DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wire_type; cbn [NutProof.DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.statements.
 { cbn[nodes List.In]in Member. cbn[NutProof.DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.statements List.In];tauto. }
 have Pending:=NutProof.DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound NutProof.DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.wires nodes targets (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End DUTLSUOuterCompletionTypes.
