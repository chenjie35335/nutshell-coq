From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTLSUMisalignmentBindings.
Module DUTLSUMisalignmentTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_17470;lo_module_0_stmt_17471;lo_module_0_stmt_17712;lo_module_0_stmt_17713;lo_module_0_stmt_17714;lo_module_0_stmt_17715;lo_module_0_stmt_17716;lo_module_0_stmt_17691;lo_module_0_stmt_17698;lo_module_0_stmt_17702;lo_module_0_stmt_17699;lo_module_0_stmt_17692;lo_module_0_stmt_17693;lo_module_0_stmt_17703;lo_module_0_stmt_17706;lo_module_0_stmt_17700;lo_module_0_stmt_17694;lo_module_0_stmt_17695;lo_module_0_stmt_17704;lo_module_0_stmt_17707;lo_module_0_stmt_17701;lo_module_0_stmt_17696;lo_module_0_stmt_17697;lo_module_0_stmt_17705;lo_module_0_stmt_17708;lo_module_0_stmt_17717;lo_module_0_stmt_17718;lo_module_0_stmt_17719;lo_module_0_stmt_17720;lo_module_0_stmt_17721;lo_module_0_stmt_17722;lo_module_0_stmt_17723].
Definition targets_1 :seq VarOrder.T := [::45519%num;45295%num;45301%num;45300%num;45294%num;45299%num;45297%num;45318%num;45311%num;45317%num;45322%num;45316%num;45310%num;45309%num;45315%num;45314%num;45308%num;45307%num;45313%num;45312%num;45306%num;45298%num;45292%num;45296%num;45248%num;45293%num;45291%num;45290%num;45247%num].
Lemma type_certificate_1:check_type_targets targets_1(Fuint 1)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_2 :seq VarOrder.T := [::45319%num;45321%num].
Lemma type_certificate_2:check_type_targets targets_2(Fuint 2)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_3 :seq VarOrder.T := [::45320%num].
Lemma type_certificate_3:check_type_targets targets_3(Fuint 3)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type; cbn [NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements.
 { cbn[nodes List.In]in Member. cbn[NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto. }
 have Pending:=NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type_1 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :
 List.In id targets_1 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires nodes targets_1(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_1.
Qed.
Theorem node_type_2 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :
 List.In id targets_2 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires nodes targets_2(Fuint 2)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_2.
Qed.
Theorem node_type_3 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :
 List.In id targets_3 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires nodes targets_3(Fuint 3)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_3.
Qed.
End DUTLSUMisalignmentTypes.
