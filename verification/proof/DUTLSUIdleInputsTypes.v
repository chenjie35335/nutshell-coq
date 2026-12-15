From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTLSUIdleInputsBindings.
Module DUTLSUIdleInputsTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_17909;lo_module_0_stmt_17932;lo_module_0_stmt_17947;lo_module_0_stmt_17962;lo_module_0_stmt_17979;lo_module_0_stmt_17987;lo_module_0_stmt_17995;lo_module_0_stmt_18003;lo_module_0_stmt_18012;lo_module_0_stmt_18022;lo_module_0_stmt_18032;lo_module_0_stmt_17879;lo_module_0_stmt_21629;lo_module_0_stmt_17885;lo_module_0_stmt_17886;lo_module_0_stmt_17978;lo_module_0_stmt_17986;lo_module_0_stmt_17994;lo_module_0_stmt_18002;lo_module_0_stmt_18011;lo_module_0_stmt_18021;lo_module_0_stmt_18031;lo_module_0_stmt_17852;lo_module_0_stmt_17853;lo_module_0_stmt_17883;lo_module_0_stmt_17884;lo_module_0_stmt_17976;lo_module_0_stmt_17984;lo_module_0_stmt_17992;lo_module_0_stmt_18000;lo_module_0_stmt_18009;lo_module_0_stmt_18019;lo_module_0_stmt_18029;lo_module_0_stmt_17854;lo_module_0_stmt_17855;lo_module_0_stmt_17856;lo_module_0_stmt_17857;lo_module_0_stmt_17858;lo_module_0_stmt_17859;lo_module_0_stmt_17860;lo_module_0_stmt_17861;lo_module_0_stmt_18067].
Definition targets_1 :seq VarOrder.T := [::44911%num;45171%num;45145%num;45151%num;45029%num;45090%num;45077%num;45064%num;45054%num;45042%num;45028%num;44958%num;45169%num;45170%num;45168%num;45166%num;45167%num;45165%num;45164%num;44968%num;44940%num].
Lemma type_certificate_1:check_type_targets targets_1(Fuint 1)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_2 :seq VarOrder.T := [::45051%num;45087%num].
Lemma type_certificate_2:check_type_targets targets_2(Fuint 2)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_4 :seq VarOrder.T := [::45074%num;45095%num;45086%num;45073%num;45061%num;45050%num;45039%num].
Lemma type_certificate_4:check_type_targets targets_4(Fuint 4)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_7 :seq VarOrder.T := [::45024%num;44953%num].
Lemma type_certificate_7:check_type_targets targets_7(Fuint 7)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_64 :seq VarOrder.T := [::41415%num;45026%num;45088%num;45075%num;45062%num;45052%num;45040%num;45025%num;44956%num].
Lemma type_certificate_64:check_type_targets targets_64(Fuint 64)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets_65 :seq VarOrder.T := [::45150%num].
Lemma type_certificate_65:check_type_targets targets_65(Fuint 65)(propagate_node_types nodes(frontier_type_table NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wire_type; cbn [NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.statements.
 { cbn[nodes List.In]in Member. cbn[NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.statements List.In];tauto. }
 have Pending:=NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type_1 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_1 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires nodes targets_1(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_1.
Qed.
Theorem node_type_2 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_2 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires nodes targets_2(Fuint 2)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_2.
Qed.
Theorem node_type_4 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_4 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires nodes targets_4(Fuint 4)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_4.
Qed.
Theorem node_type_7 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_7 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires nodes targets_7(Fuint 7)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_7.
Qed.
Theorem node_type_64 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_64 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires nodes targets_64(Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_64.
Qed.
Theorem node_type_65 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_65 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65.
Proof.
 apply(checked_type_targets_sound NutProof.DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.wires nodes targets_65(Fuint 65)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_65.
Qed.
End DUTLSUIdleInputsTypes.
