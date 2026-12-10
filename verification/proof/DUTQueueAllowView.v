From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates DUTQueueAllowControl DUTQueueHeadIndex DUTQueuePacketIndex ActualRegisterLane.
Module DUTQueueAllowView.
Definition positions := iota 62049 8.
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : DUTQueueAllowControl.DUTQueueAllowControl.nodes=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_are_nodes : all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueAllowControl.DUTQueueAllowControl.nodes=true.
Proof. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(314%num,Fuint 2);(312%num,Fuint 2)].
Lemma initial_types : all OX_T.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
 have Outside:=OX_N.all_list_member _ _ _ _ type_frames Member.
 cbn [OX_T.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma member st : List.In st DUTQueueAllowControl.DUTQueueAllowControl.nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=OX_N.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma actual_equations choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) DUTQueueAllowControl.DUTQueueAllowControl.nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Node:=OX_N.all_list_member _ _ _ _ nodes_are_nodes Member.
 destruct st; try discriminate.
 apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes.
 apply OriginalALUAssertion.snode_is_pending. exact (member _ Member).
Qed.
Print Assumptions actual_equations.
Theorem actual_allow choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store after in
 Store.acc (2220%num) store=
 [::QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow (to_nat (Store.acc (314%num) store)) (to_nat (Store.acc (312%num) store))].
Proof.
 cbn zeta.
 have [Head H]:=DUTQueueHeadIndex.DUTQueueHeadIndex.actual_head_index _ _ _ _ _ _ _ _ before after.
 have [Tail T]:=DUTQueuePacketIndex.DUTQueuePacketIndex.actual_tail_index _ _ _ _ _ _ _ _ before after.
 apply (DUTQueueAllowControl.DUTQueueAllowControl.allow_value choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) _ _ _ Head Tail).
 - unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTQueueAllowControl.DUTQueueAllowControl.frontier.
   apply List.Forall_cons; [split; [apply field_type; cbn [typed_fields List.In]; tauto|exact H]|].
   apply List.Forall_cons; [split; [apply field_type; cbn [typed_fields List.In]; tauto|exact T]|constructor].
 - exact (actual_equations _ _ _ _ _ after).
Qed.
Print Assumptions actual_allow.
End DUTQueueAllowView.
