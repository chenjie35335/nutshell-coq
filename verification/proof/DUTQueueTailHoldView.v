From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView DUTAddControlView DUTQueueTailTypes DUTQueueTailHoldFlow.
Module QSV:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition queue_tail_positions : seq(nat*nat) := [::(483,1);(498,42);(498,43);(498,44);(498,45);(498,46);(498,47);(498,48);(498,50)].
Lemma queue_tail_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) queue_tail_positions=queue_tail_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_tail_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) queue_tail_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma queue_tail_node_member st : List.In st queue_tail_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- queue_tail_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos queue_tail_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma queue_tail_nodes_tag : all(fun st=>match st with Snode _ _=>true|_=>false end)queue_tail_nodes=true.
Proof. reflexivity. Qed.
Lemma queue_tail_nodes_in_view choices phase previous inputs states (view:QSV.edge_view choices phase previous inputs states) :
 List.Forall(QVF.actual_node_equation choices phase [::](QSV.view_types view)(QSV.C.current_values(QSV.view_state view)))queue_tail_nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Flag:=TFN.all_list_member _ _ _ st queue_tail_nodes_tag Member.
 destruct st;try discriminate.
 apply(QSV.view_nodes view). apply type_source_snode_pending. exact(queue_tail_node_member _ Member).
Qed.
Theorem queue_tail_hold_in_view choices phase previous inputs states
 (view:QSV.edge_view choices phase previous inputs states) p0 p1 ready0 ready1 f0 f2 f3 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_tail_hold_frontier p0 p1 ready0 ready1 f0 f2 f3) ->
 Store.acc identifier (QSV.C.current_values(QSV.view_state view))=word) ->
 TE.vtyp (311%num) (QSV.view_types view)=Fuint 2 /\
 Store.acc (311%num) (QSV.C.current_values(QSV.view_state view))=[::p0;p1].
Proof.
 move=> Values.
 apply (queue_tail_hold_from_frontiers choices phase [::] (QSV.view_types view)
 (QSV.C.current_values(QSV.view_state view)) p0 p1 ready0 ready1 f0 f2 f3).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member. split.
   + have Types:=queue_tail_types_in_view choices phase previous inputs states view.
     apply (proj1(List.Forall_forall _ _) Types (identifier,typ)).
     cbn[queue_tail_hold_frontier List.In] in Member.
     repeat destruct Member as [Equal|Member]; try contradiction; inversion Equal; subst;
       cbn[queue_tail_type_frontier List.In]; tauto.
   + exact (Values _ _ _ Member).
 - exact (queue_tail_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions queue_tail_hold_in_view.
