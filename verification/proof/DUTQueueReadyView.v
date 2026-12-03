From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView DUTAddControlView DUTQueueReadyTypes DUTQueueReadyFlow.
Module QSV:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition queue_ready_positions : seq(nat*nat) := [::(484,97);(484,98);(484,99);(484,100);(484,101);(484,102);(484,103);(484,104);(494,105);(494,106);(494,107);(494,108)].
Lemma queue_ready_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) queue_ready_positions=queue_ready_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_ready_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) queue_ready_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_ready_node_member st : List.In st queue_ready_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- queue_ready_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos queue_ready_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma queue_ready_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end)queue_ready_nodes=true.
Proof. reflexivity. Qed.
Lemma queue_ready_nodes_in_view choices phase previous inputs states (view:QSV.edge_view choices phase previous inputs states) :
 List.Forall(QVF.actual_node_equation choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)))queue_ready_nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Flag:=TFN.all_list_member _ _ _ st queue_ready_nodes_tag Member.
 destruct st;try discriminate.
 apply(QSV.view_nodes view). apply type_source_snode_pending. exact(queue_ready_node_member _ Member).
Qed.
Theorem queue_ready_equal_in_view choices phase previous inputs states
 (view:QSV.edge_view choices phase previous inputs states) p0 p1 v0 v1 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_ready_equal_frontier p0 p1 v0 v1) ->
 Store.acc identifier (QSV.C.current_values(QSV.view_state view))=word) ->
 forall identifier typ word, List.In (identifier,(typ,word)) queue_ready_targets ->
 TE.vtyp identifier (QSV.view_types view)=typ /\
 Store.acc identifier (QSV.C.current_values(QSV.view_state view))=word.
Proof.
 move=> Values.
 apply (queue_ready_equal_from_frontiers choices phase [::] (QSV.view_types view)
 (QSV.C.current_values(QSV.view_state view)) p0 p1 v0 v1).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split.
   + have Types:=queue_ready_types_in_view choices phase previous inputs states view.
     apply (proj1(List.Forall_forall _ _) Types (identifier,typ)).
     cbn[queue_ready_equal_frontier List.In] in Member.
     repeat destruct Member as [Equal|Member]; try contradiction; inversion Equal; subst;
       cbn[queue_ready_type_frontier List.In]; tauto.
   + exact (Values _ _ _ Member).
 - exact (queue_ready_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions queue_ready_equal_in_view.
