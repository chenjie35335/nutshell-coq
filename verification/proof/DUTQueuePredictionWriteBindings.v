From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketWriteSemantics.
Module DUTQueuePredictionWriteBindings.
Import QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Definition lane_0 : lane := {|reg := (968%num);width := 39;slot := 0;input0 := (3386%num);input1 := (2995%num);arb := (3328%num);arb_alias := (3327%num);head := (3213%num);enq0 := (2871%num);second_alias := (2994%num);second := (2872%num);port := (2437%num);gate := (966%num);zero := (1738%num);reset_alias := (967%num)|}.
Definition lane_1 : lane := {|reg := (803%num);width := 39;slot := 1;input0 := (3386%num);input1 := (2995%num);arb := (3328%num);arb_alias := (3327%num);head := (3212%num);enq0 := (2869%num);second_alias := (2994%num);second := (2870%num);port := (2436%num);gate := (801%num);zero := (1683%num);reset_alias := (802%num)|}.
Definition lane_2 : lane := {|reg := (638%num);width := 39;slot := 2;input0 := (3386%num);input1 := (2995%num);arb := (3328%num);arb_alias := (3327%num);head := (3211%num);enq0 := (2867%num);second_alias := (2994%num);second := (2868%num);port := (2435%num);gate := (636%num);zero := (1628%num);reset_alias := (637%num)|}.
Definition lane_3 : lane := {|reg := (473%num);width := 39;slot := 3;input0 := (3386%num);input1 := (2995%num);arb := (3328%num);arb_alias := (3327%num);head := (3210%num);enq0 := (2865%num);second_alias := (2994%num);second := (2866%num);port := (2434%num);gate := (471%num);zero := (1573%num);reset_alias := (472%num)|}.
Definition lane_4 : lane := {|reg := (812%num);width := 64;slot := 0;input0 := (3333%num);input1 := (2891%num);arb := (3224%num);arb_alias := (3222%num);head := (3005%num);enq0 := (2455%num);second_alias := (2889%num);second := (2456%num);port := (2229%num);gate := (810%num);zero := (1686%num);reset_alias := (811%num)|}.
Definition lane_5 : lane := {|reg := (647%num);width := 64;slot := 1;input0 := (3333%num);input1 := (2891%num);arb := (3224%num);arb_alias := (3222%num);head := (3004%num);enq0 := (2453%num);second_alias := (2889%num);second := (2454%num);port := (2228%num);gate := (645%num);zero := (1631%num);reset_alias := (646%num)|}.
Definition lane_6 : lane := {|reg := (482%num);width := 64;slot := 2;input0 := (3333%num);input1 := (2891%num);arb := (3224%num);arb_alias := (3222%num);head := (3003%num);enq0 := (2451%num);second_alias := (2889%num);second := (2452%num);port := (2227%num);gate := (480%num);zero := (1576%num);reset_alias := (481%num)|}.
Definition lane_7 : lane := {|reg := (317%num);width := 64;slot := 3;input0 := (3333%num);input1 := (2891%num);arb := (3224%num);arb_alias := (3222%num);head := (3001%num);enq0 := (2448%num);second_alias := (2889%num);second := (2449%num);port := (2226%num);gate := (315%num);zero := (1521%num);reset_alias := (316%num)|}.
Definition lanes := [::lane_0;lane_1;lane_2;lane_3;lane_4;lane_5;lane_6;lane_7].
Definition lane_at field position := nth lane_0 lanes (field*4+position).
Definition locations : seq (seq(nat*nat)) := [::[::(484,117);(485,52);(485,53);(487,69);(489,37);(489,38);(491,54);(493,20);(499,80);(501,44)];[::(484,117);(485,52);(485,54);(487,70);(489,37);(489,39);(491,55);(493,21);(500,7);(501,99)];[::(484,117);(485,52);(485,55);(487,71);(489,37);(489,40);(491,56);(493,22);(500,62);(502,26)];[::(484,117);(485,52);(485,56);(487,72);(489,37);(489,41);(491,57);(493,23);(500,117);(502,81)];[::(485,41);(487,56);(487,57);(489,21);(491,41);(491,42);(493,6);(494,100);(500,4);(501,96)];[::(485,41);(487,56);(487,58);(489,22);(491,41);(491,43);(493,7);(494,101);(500,59);(502,23)];[::(485,41);(487,56);(487,59);(489,23);(491,41);(491,44);(493,8);(494,102);(500,114);(502,78)];[::(485,41);(487,56);(487,60);(489,24);(491,41);(491,45);(493,9);(494,103);(501,41);(503,5)]].
Definition source_at (pos:nat*nat) := nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2.
Definition source_position_valid (pos:nat*nat) := (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree.
Lemma actual_nodes : map nodes lanes = map (map source_at) locations.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (all source_position_valid) locations=true.
Proof. vm_compute. reflexivity. Qed.
Lemma at_member field position : field < 2 -> position < 4 -> List.In (lane_at field position) lanes.
Proof.
 destruct field as [|[|[|[|[|field]]]]]; destruct position as [|[|[|[|position]]]];
 try (cbn; discriminate); intros _ _; vm_compute; tauto.
Qed.
Definition typed_fields : seq (VarOrder.T*fgtyp) := [::((3386%num),Fuint 39);((2995%num),Fuint 39);((3333%num),Fuint 64);((2891%num),Fuint 64)].
Lemma initial_types : all OX_T.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids OX_C.type_env TE.vtyp.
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
Lemma nodes_in_model : List.Forall (fun row => List.Forall (fun st => List.In st lo_module_0_stmts) row) (map nodes lanes).
Proof.
 rewrite actual_nodes. apply List.Forall_forall. move=> row Member.
 apply List.in_map_iff in Member as [ps [Equal Member]]. subst row.
 have Valid:=OX_N.all_list_member _ _ _ _ positions_valid Member.
 apply List.Forall_forall. move=> st Statement.
 apply List.in_map_iff in Statement as [position [Equal Position]]. subst st.
 have Good:=OX_N.all_list_member _ _ _ _ Valid Position.
 move/andP:Good=>[Bound Has]. rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma node_pending field sink body : List.In field lanes -> List.In (@Snode VarOrder.T sink body) (nodes field) ->
 List.In (@Snode VarOrder.T sink body) (OX_C.pending lo_module_0_stmts).
Proof.
 intros Field Node. apply OriginalALUAssertion.snode_is_pending.
 have Row : List.In (nodes field) (map nodes lanes) by exact (List.in_map _ _ _ Field).
 exact ((proj1 (List.Forall_forall _ _) ((proj1 (List.Forall_forall _ _) nodes_in_model) _ Row)) _ Node).
Qed.
Print Assumptions actual_nodes.
Print Assumptions field_type.
Print Assumptions node_pending.
End DUTQueuePredictionWriteBindings.
