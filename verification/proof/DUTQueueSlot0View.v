From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView DUTAddControlView DUTQueueSlot0Types DUTQueueSlot0Flow QueueSlot0ValidIf.
Module QSV:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition queue_validif_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_63389;lo_module_0_stmt_63393;lo_module_0_stmt_63373;lo_module_0_stmt_63377;lo_module_0_stmt_63557].
Definition queue_push_positions : seq(nat*nat) := [::(484,110);(484,111);(484,112);(484,105);(484,106);(484,107);(484,109);(489,25);(489,26);(490,109);(484,108);(484,113);(484,114);(485,29);(486,124);(486,125);(488,101);(490,110);(492,86);(494,52);(490,104);(485,28);(486,119);(486,120);(488,97);(490,105);(492,82);(494,48);(491,1);(485,33);(487,16);(487,17);(488,117);(491,2);(492,102);(494,68);(490,124);(485,32);(487,11);(487,12);(488,113);(490,125);(492,98);(494,64);(489,27);(484,115);(485,42);(485,43);(487,61);(489,28);(491,46);(493,12);(499,120);(501,84);(499,119);(501,83);(499,124);(501,88);(499,123);(501,87);(499,78);(501,42)].
Lemma queue_push_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) queue_push_positions=queue_slot0_push_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_push_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) queue_push_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_push_node_member st : List.In st queue_slot0_push_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- queue_push_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos queue_push_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma queue_push_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end)queue_slot0_push_nodes=true.
Proof. reflexivity. Qed.
Lemma queue_push_nodes_in_view choices phase previous inputs states (view:QSV.edge_view choices phase previous inputs states) :
 List.Forall(QVF.actual_node_equation choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)))queue_slot0_push_nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Flag:=TFN.all_list_member _ _ _ st queue_push_nodes_tag Member.
 destruct st;try discriminate.
 apply(QSV.view_nodes view). apply type_source_snode_pending. exact(queue_push_node_member _ Member).
Qed.
Definition queue_pop_positions : seq(nat*nat) := [::(495,30);(495,31);(495,32);(503,18);(495,34);(495,35);(495,36);(503,19);(495,14);(495,15);(495,16);(503,14);(495,18);(495,19);(495,20);(503,15);(496,70);(496,71);(496,72);(503,60)].
Lemma queue_pop_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) queue_pop_positions=queue_slot0_pop_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_pop_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) queue_pop_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_pop_node_member st : List.In st queue_slot0_pop_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- queue_pop_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos queue_pop_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma queue_pop_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end)queue_slot0_pop_nodes=true.
Proof. reflexivity. Qed.
Lemma queue_pop_nodes_in_view choices phase previous inputs states (view:QSV.edge_view choices phase previous inputs states) :
 List.Forall(QVF.actual_node_equation choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)))queue_slot0_pop_nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Flag:=TFN.all_list_member _ _ _ st queue_pop_nodes_tag Member.
 destruct st;try discriminate.
 apply(QSV.view_nodes view). apply type_source_snode_pending. exact(queue_pop_node_member _ Member).
Qed.
Definition queue_validif_positions : seq(nat*nat) := [::(495,29);(495,33);(495,13);(495,17);(496,69)].
Lemma queue_validif_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) queue_validif_positions=queue_validif_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_validif_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) queue_validif_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_validif_node_member st : List.In st queue_validif_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- queue_validif_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos queue_validif_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma queue_validif_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end)queue_validif_nodes=true.
Proof. reflexivity. Qed.
Lemma queue_validif_nodes_in_view choices phase previous inputs states (view:QSV.edge_view choices phase previous inputs states) :
 List.Forall(QVF.actual_node_equation choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)))queue_validif_nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Flag:=TFN.all_list_member _ _ _ st queue_validif_nodes_tag Member.
 destruct st;try discriminate.
 apply(QSV.view_nodes view). apply type_source_snode_pending. exact(queue_validif_node_member _ Member).
Qed.
Lemma queue_slot0_view_type {choices phase previous inputs states}(view:QSV.edge_view choices phase previous inputs states) identifier typ :
 List.In(identifier,typ) queue_slot0_type_frontier -> TE.vtyp identifier(QSV.view_types view)=typ.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _) (queue_slot0_types_in_view choices phase previous inputs states view) (identifier,typ) Member). Qed.
Lemma queue_push_frontier_type_coverage (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) : all(fun field=>(field.1,field.2.1) \in queue_slot0_type_frontier)(queue_slot0_push_frontier w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999)=true.
Proof. reflexivity. Qed.
Theorem queue_slot0_push_in_view choices phase previous inputs states(view:QSV.edge_view choices phase previous inputs states) (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_slot0_push_frontier w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999) -> Store.acc identifier(QSV.C.current_values(QSV.view_state view))=word) ->
 forall identifier typ word,List.In(identifier,(typ,word))queue_slot0_push_targets ->
 TE.vtyp identifier(QSV.view_types view)=typ /\ Store.acc identifier(QSV.C.current_values(QSV.view_state view))=word.
Proof.
 move=> Values. apply(queue_slot0_push_from_frontiers choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)) w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split;last exact(Values _ _ _ Member).
   apply(queue_slot0_view_type view). exact(control_mem_list _ _ _ (TFN.all_list_member _ _ _ _ (queue_push_frontier_type_coverage w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999) Member)).
 - exact(queue_push_nodes_in_view choices phase previous inputs states view).
Qed.
Lemma queue_slot0_validif_in_view {choices phase previous inputs states}(view:QSV.edge_view choices phase previous inputs states) sink payload width :
 List.In(@Snode VarOrder.T sink (@Evalidif VarOrder.T (QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero (312%num))(@Eref VarOrder.T payload)))queue_validif_nodes ->
 List.In(payload,Fuint width)queue_slot0_type_frontier ->
 Store.acc (312%num)(QSV.C.current_values(QSV.view_state view))=[::false;false] ->
 TE.vtyp sink(QSV.view_types view)=Fuint width /\
 Store.acc sink(QSV.C.current_values(QSV.view_state view))=LoCircuit.LoCircuit.fit(Fuint width)(Store.acc payload(QSV.C.current_values(QSV.view_state view))).
Proof.
 move=> Member TypeMember Index.
 apply(QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero_validif_value choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)) sink (312%num) payload width).
 - apply(queue_slot0_view_type view). cbn[queue_slot0_type_frontier List.In];tauto.
 - exact Index.
 - exact(queue_slot0_view_type view _ _ TypeMember).
 - apply(QSV.view_nodes view). apply type_source_snode_pending. exact(queue_validif_node_member _ Member).
Qed.
Print Assumptions queue_slot0_push_in_view.
Print Assumptions queue_slot0_validif_in_view.
