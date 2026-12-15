From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates ReferenceNarrowLoadDataBindings ReferenceMemoryOrdinaryLoadsAddressTypes.
Module ReferenceNarrowLoadDataTypes.


Definition nodes:=NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.statements.
Definition frontiers_table:=NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.wires++[::(32548%num,Fuint 64);(32205%num,Fuint 64);(31846%num,Fuint 64);(31486%num,Fuint 64);(31182%num,Fuint 64);(28865%num,Fuint 64)].
Definition targets1:seq VarOrder.T:=[::32735%num;32734%num;32732%num;32730%num;32541%num;32540%num;32392%num;32391%num;32389%num;32387%num;32198%num;32197%num;32033%num;32032%num;32030%num;32028%num;31839%num;31838%num;31673%num;31672%num;31670%num;31668%num;31369%num;31368%num;31366%num;31364%num;29052%num;29051%num;29049%num;29047%num].
Lemma certificate1:check_type_targets targets1(Fuint 1)(propagate_node_types nodes(frontier_type_table frontiers_table))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets3:seq VarOrder.T:=[::32736%num;32393%num;32034%num;31674%num;31370%num;29053%num].
Lemma certificate3:check_type_targets targets3(Fuint 3)(propagate_node_types nodes(frontier_type_table frontiers_table))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets6:seq VarOrder.T:=[::32545%num;32202%num;31843%num;31482%num;31179%num;28862%num].
Lemma certificate6:check_type_targets targets6(Fuint 6)(propagate_node_types nodes(frontier_type_table frontiers_table))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets8:seq VarOrder.T:=[::32538%num;31478%num].
Lemma certificate8:check_type_targets targets8(Fuint 8)(propagate_node_types nodes(frontier_type_table frontiers_table))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets16:seq VarOrder.T:=[::32195%num;31175%num].
Lemma certificate16:check_type_targets targets16(Fuint 16)(propagate_node_types nodes(frontier_type_table frontiers_table))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets32:seq VarOrder.T:=[::31836%num;31837%num;28858%num].
Lemma certificate32:check_type_targets targets32(Fuint 32)(propagate_node_types nodes(frontier_type_table frontiers_table))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets48:seq VarOrder.T:=[::32196%num].
Lemma certificate48:check_type_targets targets48(Fuint 48)(propagate_node_types nodes(frontier_type_table frontiers_table))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets56:seq VarOrder.T:=[::32539%num].
Lemma certificate56:check_type_targets targets56(Fuint 56)(propagate_node_types nodes(frontier_type_table frontiers_table))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets64:seq VarOrder.T:=[::32733%num;32731%num;32729%num;32543%num;24316%num;32544%num;32542%num;32537%num;32536%num;32390%num;32388%num;32386%num;32200%num;32201%num;32199%num;32194%num;32193%num;32031%num;32029%num;32027%num;31841%num;31842%num;31840%num;31835%num;31834%num;31671%num;31669%num;31667%num;31480%num;31481%num;31479%num;31477%num;31476%num;31367%num;31365%num;31363%num;31177%num;31178%num;31176%num;31174%num;31173%num;29050%num;29048%num;29046%num;28860%num;28861%num;28859%num;28857%num;28856%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types nodes(frontier_type_table frontiers_table))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):frontier_type_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontiers_table.
Proof.
 unfold frontier_type_facts,frontiers_table,NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.wires.
 apply List.Forall_cons;first by apply NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.wire_type;cbn[NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.wires List.In];tauto.
 repeat(apply List.Forall_cons;[apply ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.node64;cbn[ReferenceMemoryOrdinaryLoadsAddressTypes.ReferenceMemoryOrdinaryLoadsAddressTypes.targets64 List.In];tauto|]).
 constructor.
Qed.
Lemma equations choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(fun st=>match st with Snode sink body=>LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))sink body|_=>False end)nodes.
Proof.
 apply List.Forall_forall. move=>st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.ReferenceNarrowLoadDataBindings.ReferenceNarrowLoadDataBindings.member_pending _ Member)).
Qed.
Lemma node1 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets1 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply(checked_type_targets_sound frontiers_table nodes targets1(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact certificate1.
Qed.
Lemma node3 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets3 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
Proof.
 apply(checked_type_targets_sound frontiers_table nodes targets3(Fuint 3)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact certificate3.
Qed.
Lemma node6 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets6 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof.
 apply(checked_type_targets_sound frontiers_table nodes targets6(Fuint 6)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact certificate6.
Qed.
Lemma node8 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets8 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8.
Proof.
 apply(checked_type_targets_sound frontiers_table nodes targets8(Fuint 8)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact certificate8.
Qed.
Lemma node16 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets16 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16.
Proof.
 apply(checked_type_targets_sound frontiers_table nodes targets16(Fuint 16)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact certificate16.
Qed.
Lemma node32 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets32 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 apply(checked_type_targets_sound frontiers_table nodes targets32(Fuint 32)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact certificate32.
Qed.
Lemma node48 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets48 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 48.
Proof.
 apply(checked_type_targets_sound frontiers_table nodes targets48(Fuint 48)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact certificate48.
Qed.
Lemma node56 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets56 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 56.
Proof.
 apply(checked_type_targets_sound frontiers_table nodes targets56(Fuint 56)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact certificate56.
Qed.
Lemma node64 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets64 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 apply(checked_type_targets_sound frontiers_table nodes targets64(Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact certificate64.
Qed.
End ReferenceNarrowLoadDataTypes.
