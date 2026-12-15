From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTLSUPartialFlagBindings.
Module DUTLSUPartialFlagTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_17470;lo_module_0_stmt_17471;lo_module_0_stmt_17472;lo_module_0_stmt_17473;lo_module_0_stmt_17474].
Definition targets_1 :seq VarOrder.T := [::45519%num;45295%num;45518%num;45517%num;45304%num].
Lemma type_certificate_1:check_type_targets targets_1(Fuint 1)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wire_type; cbn [NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.statements.
 { cbn[nodes List.In]in Member. cbn[NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.statements List.In];tauto. }
 have Pending:=NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type_1 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :
 List.In id targets_1 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wires nodes targets_1(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_1.
Qed.
End DUTLSUPartialFlagTypes.
