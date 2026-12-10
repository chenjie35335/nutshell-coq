From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketWriteSemantics.
Module DUTQueueControlWriteBindings.
Import QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Definition lane_0 : lane := {|reg := (836%num);width := 5;slot := 0;input0 := (3342%num);input1 := (2907%num);arb := (3240%num);arb_alias := (3239%num);head := (3037%num);enq0 := (2519%num);second_alias := (2906%num);second := (2520%num);port := (2261%num);gate := (834%num);zero := (1694%num);reset_alias := (835%num)|}.
Definition lane_1 : lane := {|reg := (671%num);width := 5;slot := 1;input0 := (3342%num);input1 := (2907%num);arb := (3240%num);arb_alias := (3239%num);head := (3036%num);enq0 := (2517%num);second_alias := (2906%num);second := (2518%num);port := (2260%num);gate := (669%num);zero := (1639%num);reset_alias := (670%num)|}.
Definition lane_2 : lane := {|reg := (506%num);width := 5;slot := 2;input0 := (3342%num);input1 := (2907%num);arb := (3240%num);arb_alias := (3239%num);head := (3035%num);enq0 := (2515%num);second_alias := (2906%num);second := (2516%num);port := (2259%num);gate := (504%num);zero := (1584%num);reset_alias := (505%num)|}.
Definition lane_3 : lane := {|reg := (341%num);width := 5;slot := 3;input0 := (3342%num);input1 := (2907%num);arb := (3240%num);arb_alias := (3239%num);head := (3034%num);enq0 := (2513%num);second_alias := (2906%num);second := (2514%num);port := (2258%num);gate := (339%num);zero := (1529%num);reset_alias := (340%num)|}.
Definition lane_4 : lane := {|reg := (839%num);width := 1;slot := 0;input0 := (3343%num);input1 := (2909%num);arb := (3242%num);arb_alias := (3241%num);head := (3041%num);enq0 := (2527%num);second_alias := (2908%num);second := (2528%num);port := (2265%num);gate := (837%num);zero := (1695%num);reset_alias := (838%num)|}.
Definition lane_5 : lane := {|reg := (674%num);width := 1;slot := 1;input0 := (3343%num);input1 := (2909%num);arb := (3242%num);arb_alias := (3241%num);head := (3040%num);enq0 := (2525%num);second_alias := (2908%num);second := (2526%num);port := (2264%num);gate := (672%num);zero := (1640%num);reset_alias := (673%num)|}.
Definition lane_6 : lane := {|reg := (509%num);width := 1;slot := 2;input0 := (3343%num);input1 := (2909%num);arb := (3242%num);arb_alias := (3241%num);head := (3039%num);enq0 := (2523%num);second_alias := (2908%num);second := (2524%num);port := (2263%num);gate := (507%num);zero := (1585%num);reset_alias := (508%num)|}.
Definition lane_7 : lane := {|reg := (344%num);width := 1;slot := 3;input0 := (3343%num);input1 := (2909%num);arb := (3242%num);arb_alias := (3241%num);head := (3038%num);enq0 := (2521%num);second_alias := (2908%num);second := (2522%num);port := (2262%num);gate := (342%num);zero := (1530%num);reset_alias := (343%num)|}.
Definition lanes := [::lane_0;lane_1;lane_2;lane_3;lane_4;lane_5;lane_6;lane_7].
Definition lane_at field position := nth lane_0 lanes (field*4+position).
Definition locations : seq (seq(nat*nat)) := [::[::(485,33);(487,16);(487,17);(488,117);(491,1);(491,2);(492,102);(494,68);(499,124);(501,88)];[::(485,33);(487,16);(487,18);(488,118);(491,1);(491,3);(492,103);(494,69);(500,51);(502,15)];[::(485,33);(487,16);(487,19);(488,119);(491,1);(491,4);(492,104);(494,70);(500,106);(502,70)];[::(485,33);(487,16);(487,20);(488,120);(491,1);(491,5);(492,105);(494,71);(501,33);(502,125)];[::(485,32);(487,11);(487,12);(488,113);(490,124);(490,125);(492,98);(494,64);(499,123);(501,87)];[::(485,32);(487,11);(487,13);(488,114);(490,124);(490,126);(492,99);(494,65);(500,50);(502,14)];[::(485,32);(487,11);(487,14);(488,115);(490,124);(490,127);(492,100);(494,66);(500,105);(502,69)];[::(485,32);(487,11);(487,15);(488,116);(490,124);(491,0);(492,101);(494,67);(501,32);(502,124)]].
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
Definition typed_fields : seq (VarOrder.T*fgtyp) := [::((3342%num),Fuint 5);((2907%num),Fuint 5);((3343%num),Fuint 1);((2909%num),Fuint 1)].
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
End DUTQueueControlWriteBindings.
