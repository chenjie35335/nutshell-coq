From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView ActualRegisterLane DUTQueueControlInputTypes.
Module QueueControlInputWire.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Definition issue_connections : seq C.stmt := [::lo_module_0_stmt_15499;lo_module_0_stmt_13366;lo_module_0_stmt_15498;lo_module_0_stmt_13365;lo_module_0_stmt_15503;lo_module_0_stmt_13370;lo_module_0_stmt_15502;lo_module_0_stmt_13369;lo_module_0_stmt_15457;lo_module_0_stmt_13324;lo_module_0_stmt_11715].
Definition issue_positions : seq(nat*nat) := [::(121,11);(104,54);(121,10);(104,53);(121,15);(104,58);(121,14);(104,57);(120,97);(104,12);(91,67)].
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
 List.In(id,Fuint width)queue_control_input_type_frontier -> TE.vtyp id(V.view_types view)=Fuint width.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _)(queue_control_input_types_in_view choices phase previous inputs states view)(id,Fuint width)Member). Qed.
Lemma issue_reference {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) sink source width :
 List.In(@Sfcnct VarOrder.T sink (@Eref VarOrder.T source))issue_connections -> List.In(sink,Fuint width)queue_control_input_type_frontier ->
 Store.acc sink(L.lane_store view)=C.fit(Fuint width)(Store.acc source(L.lane_store view)).
Proof.
 move=> Member Typed. apply(L.lane_reference_connection view sink source width);[exact(issue_connection_pending _ _ Member)|exact(issue_wire_type view _ _ Typed)].
Qed.
Ltac issue_ref := apply issue_reference;[cbn[issue_connections List.In];tauto|cbn[queue_control_input_type_frontier List.In];tauto].
Theorem control_input_3346 {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 Store.acc (48462%num) (L.lane_store view)=from_nat 7 64 ->
 Store.acc (3346%num) (L.lane_store view)=from_nat 7 64.
Proof.
 move=> Source.
 have E3346:Store.acc (3346%num) (L.lane_store view)=C.fit (Fuint 7) (Store.acc (46668%num) (L.lane_store view)) by issue_ref.
 have E46668:Store.acc (46668%num) (L.lane_store view)=C.fit (Fuint 7) (Store.acc (48462%num) (L.lane_store view)) by issue_ref.
 by rewrite E3346 E46668 Source.
Qed.
Print Assumptions control_input_3346.
Theorem control_input_3347 {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 Store.acc (48463%num) (L.lane_store view)=from_nat 3 0 ->
 Store.acc (3347%num) (L.lane_store view)=from_nat 3 0.
Proof.
 move=> Source.
 have E3347:Store.acc (3347%num) (L.lane_store view)=C.fit (Fuint 3) (Store.acc (46669%num) (L.lane_store view)) by issue_ref.
 have E46669:Store.acc (46669%num) (L.lane_store view)=C.fit (Fuint 3) (Store.acc (48463%num) (L.lane_store view)) by issue_ref.
 by rewrite E3347 E46669 Source.
Qed.
Print Assumptions control_input_3347.
Theorem control_input_3342 {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 Store.acc (48458%num) (L.lane_store view)=from_nat 5 1 ->
 Store.acc (3342%num) (L.lane_store view)=from_nat 5 1.
Proof.
 move=> Source.
 have E3342:Store.acc (3342%num) (L.lane_store view)=C.fit (Fuint 5) (Store.acc (46664%num) (L.lane_store view)) by issue_ref.
 have E46664:Store.acc (46664%num) (L.lane_store view)=C.fit (Fuint 5) (Store.acc (48458%num) (L.lane_store view)) by issue_ref.
 by rewrite E3342 E46664 Source.
Qed.
Print Assumptions control_input_3342.
Theorem control_input_3343 {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 Store.acc (48459%num) (L.lane_store view)=from_nat 1 1 ->
 Store.acc (3343%num) (L.lane_store view)=from_nat 1 1.
Proof.
 move=> Source.
 have E3343:Store.acc (3343%num) (L.lane_store view)=C.fit (Fuint 1) (Store.acc (46665%num) (L.lane_store view)) by issue_ref.
 have E46665:Store.acc (46665%num) (L.lane_store view)=C.fit (Fuint 1) (Store.acc (48459%num) (L.lane_store view)) by issue_ref.
 by rewrite E3343 E46665 Source.
Qed.
Print Assumptions control_input_3343.
Theorem control_input_3388 {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states) :
 Store.acc (48390%num) (L.lane_store view)=from_nat 64 3211443 ->
 Store.acc (3388%num) (L.lane_store view)=from_nat 64 3211443.
Proof.
 move=> Source.
 have E3388:Store.acc (3388%num) (L.lane_store view)=C.fit (Fuint 64) (Store.acc (46710%num) (L.lane_store view)) by issue_ref.
 have E46710:Store.acc (46710%num) (L.lane_store view)=C.fit (Fuint 64) (Store.acc (48504%num) (L.lane_store view)) by issue_ref.
 have E48504:Store.acc (48504%num) (L.lane_store view)=C.fit (Fuint 64) (Store.acc (48390%num) (L.lane_store view)) by issue_ref.
 by rewrite E3388 E46710 E48504 Source.
Qed.
Print Assumptions control_input_3388.
End QueueControlInputWire.
