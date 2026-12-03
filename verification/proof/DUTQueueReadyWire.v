From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView ActualRegisterLane DUTQueueReadyTypes.
Module QueueReadyWire.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Definition issue_connections : seq C.stmt := [::lo_module_0_stmt_64540;lo_module_0_stmt_64541].
Definition issue_positions : seq(nat*nat) := [::(504,28);(504,29)].
Lemma issue_position_certificate : map(fun pos=>nth (@Sskip VarOrder.T)(segment_source_table pos.1)pos.2) issue_positions=issue_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma issue_position_valid : all(fun pos=>(pos.2<size(segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree) issue_positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma issue_connection_member st : List.In st issue_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <-issue_position_certificate. move=> Member.
 apply List.in_map_iff in Member as [pos [Equal Position]]. subst st.
 have Valid:=TFN.all_list_member _ _ _ pos issue_position_valid Position.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply(type_source_leaf_inclusion segment_source_table segment_source_tree pos.1 Has).
 exact(type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma issue_connection_filter : all(fun st=>match st with Sfcnct id _=>~~(id \in C.reg_ids lo_module_0_stmts)|_=>false end)issue_connections=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma issue_connection_pending sink body : List.In(@Sfcnct VarOrder.T sink body)issue_connections -> List.In(@Sfcnct VarOrder.T sink body)(C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split;first exact(issue_connection_member _ Member).
 exact(TFN.all_list_member _ _ _ _ issue_connection_filter Member).
Qed.
Lemma issue_wire_type {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) id width :
 List.In(id,Fuint width)queue_ready_type_frontier -> TE.vtyp id(V.view_types view)=Fuint width.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _)(queue_ready_types_in_view choices phase previous inputs states view)(id,Fuint width)Member). Qed.
Lemma issue_reference {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) sink source width :
 List.In(@Sfcnct VarOrder.T sink (@Eref VarOrder.T source))issue_connections -> List.In(sink,Fuint width)queue_ready_type_frontier ->
 Store.acc sink(L.lane_store view)=C.fit(Fuint width)(Store.acc source(L.lane_store view)).
Proof.
 move=> Member Typed. apply(L.lane_reference_connection view sink source width);[exact(issue_connection_pending _ _ Member)|exact(issue_wire_type view _ _ Typed)].
Qed.
Ltac issue_ref := apply issue_reference;[cbn[issue_connections List.In];tauto|cbn[queue_ready_type_frontier List.In];tauto].
Lemma ready_1332_from_node {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 Store.acc (1331%num) (L.lane_store view)=[::true] ->
 Store.acc (1332%num) (L.lane_store view)=[::true].
Proof.
 move=> Source.
 have E:Store.acc (1332%num) (L.lane_store view)=C.fit (Fuint 1) (Store.acc (1331%num) (L.lane_store view)) by issue_ref.
 by rewrite E Source.
Qed.
Print Assumptions ready_1332_from_node.
Lemma ready_1330_from_node {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 Store.acc (1329%num) (L.lane_store view)=[::true] ->
 Store.acc (1330%num) (L.lane_store view)=[::true].
Proof.
 move=> Source.
 have E:Store.acc (1330%num) (L.lane_store view)=C.fit (Fuint 1) (Store.acc (1329%num) (L.lane_store view)) by issue_ref.
 by rewrite E Source.
Qed.
Print Assumptions ready_1330_from_node.
End QueueReadyWire.
