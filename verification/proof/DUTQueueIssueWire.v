From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates NutCoreSegmentCertificates ReferenceAddPathTypeMembers ActualFlatEdgeView ActualRegisterLane DUTQueueIssueTypes.
Module QueueIssueWire.



Definition issue_connections : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_64603;lo_module_0_stmt_56393;lo_module_0_stmt_16623;lo_module_0_stmt_64602;lo_module_0_stmt_56392;lo_module_0_stmt_16622;lo_module_0_stmt_64607;lo_module_0_stmt_56397;lo_module_0_stmt_16627;lo_module_0_stmt_64606;lo_module_0_stmt_56396;lo_module_0_stmt_16626;lo_module_0_stmt_64561;lo_module_0_stmt_56351;lo_module_0_stmt_16581].
Definition issue_positions : seq(nat*nat) := [::(504,91);(440,73);(129,111);(504,90);(440,72);(129,110);(504,95);(440,77);(129,115);(504,94);(440,76);(129,114);(504,49);(440,31);(129,69)].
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
Lemma issue_connection_filter : all(fun st=>match st with Sfcnct id _=>~~(id \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)|_=>false end)issue_connections=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma issue_connection_pending sink body : List.In(@Sfcnct VarOrder.T sink body)issue_connections -> List.In(@Sfcnct VarOrder.T sink body)(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split;first exact(issue_connection_member _ Member).
 exact(TFN.all_list_member _ _ _ _ issue_connection_filter Member).
Qed.
Lemma issue_wire_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id width :
 List.In(id,Fuint width)queue_issue_type_frontier -> TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width.
Proof. move=> Member. exact(proj1(List.Forall_forall _ _)(queue_issue_types_in_view choices phase previous inputs states view)(id,Fuint width)Member). Qed.
Lemma issue_reference {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In(@Sfcnct VarOrder.T sink (@Eref VarOrder.T source))issue_connections -> List.In(sink,Fuint width)queue_issue_type_frontier ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint width)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Typed. apply(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width);[exact(issue_connection_pending _ _ Member)|exact(issue_wire_type view _ _ Typed)].
Qed.
Ltac issue_ref := apply issue_reference;[cbn[issue_connections List.In];tauto|cbn[queue_issue_type_frontier List.In];tauto].
Lemma isu_func_from_queue {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (1209%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 -> Store.acc (8336%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64.
Proof.
 move=> Source.
 have Edge0 : Store.acc (1210%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (1209%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge1 : Store.acc (8100%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (1210%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge2 : Store.acc (8336%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (8100%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 by rewrite Edge2 Edge1 Edge0 Source.
Qed.
Print Assumptions isu_func_from_queue.
Lemma isu_fu_from_queue {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (1211%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 -> Store.acc (8337%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=> Source.
 have Edge0 : Store.acc (1212%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (1211%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge1 : Store.acc (8101%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (1212%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge2 : Store.acc (8337%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc (8101%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 by rewrite Edge2 Edge1 Edge0 Source.
Qed.
Print Assumptions isu_fu_from_queue.
Lemma isu_dest_from_queue {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (1201%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5 1 -> Store.acc (8332%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5 1.
Proof.
 move=> Source.
 have Edge0 : Store.acc (1202%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (1201%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge1 : Store.acc (8096%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (1202%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge2 : Store.acc (8332%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc (8096%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 by rewrite Edge2 Edge1 Edge0 Source.
Qed.
Print Assumptions isu_dest_from_queue.
Lemma isu_wen_from_queue {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (1203%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 1 1 -> Store.acc (8333%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 1 1.
Proof.
 move=> Source.
 have Edge0 : Store.acc (1204%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (1203%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge1 : Store.acc (8097%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (1204%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge2 : Store.acc (8333%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (8097%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 by rewrite Edge2 Edge1 Edge0 Source.
Qed.
Print Assumptions isu_wen_from_queue.
Lemma isu_instr_from_queue {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (1293%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 64 3211443 -> Store.acc (8378%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 64 3211443.
Proof.
 move=> Source.
 have Edge0 : Store.acc (1294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (1293%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge1 : Store.acc (8142%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (1294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 have Edge2 : Store.acc (8378%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (8142%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by issue_ref.
 by rewrite Edge2 Edge1 Edge0 Source.
Qed.
Print Assumptions isu_instr_from_queue.
End QueueIssueWire.
