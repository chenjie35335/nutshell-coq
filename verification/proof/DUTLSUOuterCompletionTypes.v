From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTLSUOuterCompletionBindings.
Module DUTLSUOuterCompletionTypes.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module B := DUTLSUOuterCompletionBindings.DUTLSUOuterCompletionBindings.
Definition nodes : seq V.C.stmt := [::lo_module_0_stmt_17934;lo_module_0_stmt_17949;lo_module_0_stmt_17964;lo_module_0_stmt_17982;lo_module_0_stmt_17990;lo_module_0_stmt_17998;lo_module_0_stmt_18006;lo_module_0_stmt_18015;lo_module_0_stmt_18025;lo_module_0_stmt_17874;lo_module_0_stmt_17864;lo_module_0_stmt_17865;lo_module_0_stmt_17875;lo_module_0_stmt_17889;lo_module_0_stmt_18035;lo_module_0_stmt_18039;lo_module_0_stmt_18040;lo_module_0_stmt_18041;lo_module_0_stmt_18043;lo_module_0_stmt_17879].
Definition targets : seq VarOrder.T := [::45019%num;45155%num;44996%num;44995%num;45020%num;45011%num;45014%num;45013%num;45010%num;44983%num;44911%num].
Lemma type_certificate : check_type_targets targets (Fuint 1)
 (propagate_node_types nodes (frontier_type_table B.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts V.C.pending V.C.reg_ids V.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:V.edge_view choices phase previous inputs states) :
 frontier_type_facts (V.view_types view) B.wires.
Proof.
 unfold frontier_type_facts,B.wires.
 repeat (apply List.Forall_cons; [apply B.wire_type; cbn [B.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:V.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (V.view_types view)
 (V.C.current_values (V.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st B.statements.
 { cbn[nodes List.In]in Member. cbn[B.statements List.In];tauto. }
 have Pending:=B.member_pending st Included.
 destruct st; try discriminate Tag. exact (V.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:V.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (V.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound B.wires nodes targets (Fuint 1) (V.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (V.view_types view)
 (V.C.current_values (V.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End DUTLSUOuterCompletionTypes.
