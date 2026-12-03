From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView DUTAddControlView DUTQueueOperandPushTypes DUTQueueOperandPushFlow QueueSlot0ValidIf.
Module QSV:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition queue_validif_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_63389;lo_module_0_stmt_63393;lo_module_0_stmt_63373;lo_module_0_stmt_63377;lo_module_0_stmt_63557].
Definition queue_push_positions : seq(nat*nat) := [::(484,110);(484,111);(484,112);(484,105);(484,106);(484,107);(484,109);(489,25);(489,26);(490,94);(484,108);(484,113);(484,114);(485,26);(486,109);(486,110);(488,89);(490,95);(492,74);(494,40);(490,99);(485,27);(486,114);(486,115);(488,93);(490,100);(492,78);(494,44);(490,114);(485,30);(487,1);(487,2);(488,105);(490,115);(492,90);(494,56);(490,119);(485,31);(487,6);(487,7);(488,109);(490,120);(492,94);(494,60);(499,117);(501,81);(499,118);(501,82);(499,121);(501,85);(499,122);(501,86)].
Lemma queue_push_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) queue_push_positions=queue_operand_slot0_push_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_push_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) queue_push_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_push_node_member st : List.In st queue_operand_slot0_push_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- queue_push_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos queue_push_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma queue_push_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end)queue_operand_slot0_push_nodes=true.
Proof. reflexivity. Qed.
Lemma queue_push_nodes_in_view choices phase previous inputs states (view:QSV.edge_view choices phase previous inputs states) :
 List.Forall(QVF.actual_node_equation choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)))queue_operand_slot0_push_nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Flag:=TFN.all_list_member _ _ _ st queue_push_nodes_tag Member.
 destruct st;try discriminate.
 apply(QSV.view_nodes view). apply type_source_snode_pending. exact(queue_push_node_member _ Member).
Qed.
Lemma queue_slot0_view_type {choices phase previous inputs states}(view:QSV.edge_view choices phase previous inputs states) identifier typ :
 List.In(identifier,typ) queue_operand_push_type_frontier -> TE.vtyp identifier(QSV.view_types view)=typ.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _) (queue_operand_push_types_in_view choices phase previous inputs states view) (identifier,typ) Member). Qed.
Lemma queue_push_frontier_type_coverage (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) : all(fun field=>(field.1,field.2.1) \in queue_operand_push_type_frontier)(queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921)=true.
Proof. reflexivity. Qed.
Theorem queue_operand_slot0_push_in_view choices phase previous inputs states(view:QSV.edge_view choices phase previous inputs states) (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921) -> Store.acc identifier(QSV.C.current_values(QSV.view_state view))=word) ->
 forall identifier typ word,List.In(identifier,(typ,word))queue_operand_slot0_push_targets ->
 TE.vtyp identifier(QSV.view_types view)=typ /\ Store.acc identifier(QSV.C.current_values(QSV.view_state view))=word.
Proof.
 move=> Values. apply(queue_operand_slot0_push_from_frontiers choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)) w842 w845 w854 w857 w2911 w2913 w2919 w2921).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split;last exact(Values _ _ _ Member).
   apply(queue_slot0_view_type view). exact(control_mem_list _ _ _ (TFN.all_list_member _ _ _ _ (queue_push_frontier_type_coverage w842 w845 w854 w857 w2911 w2913 w2919 w2921) Member)).
 - exact(queue_push_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions queue_operand_slot0_push_in_view.
