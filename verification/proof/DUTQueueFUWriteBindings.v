From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketWriteSemantics.
Module DUTQueueFUWriteBindings.
Import QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Definition lane_0 : lane := {|reg := (851%num);width := 3;slot := 0;input0 := (3347%num);input1 := (2917%num);arb := (3250%num);arb_alias := (3249%num);head := (3057%num);enq0 := (2559%num);second_alias := (2916%num);second := (2560%num);port := (2281%num);gate := (849%num);zero := (1699%num);reset_alias := (850%num)|}.
Definition lane_1 : lane := {|reg := (686%num);width := 3;slot := 1;input0 := (3347%num);input1 := (2917%num);arb := (3250%num);arb_alias := (3249%num);head := (3056%num);enq0 := (2557%num);second_alias := (2916%num);second := (2558%num);port := (2280%num);gate := (684%num);zero := (1644%num);reset_alias := (685%num)|}.
Definition lane_2 : lane := {|reg := (521%num);width := 3;slot := 2;input0 := (3347%num);input1 := (2917%num);arb := (3250%num);arb_alias := (3249%num);head := (3055%num);enq0 := (2555%num);second_alias := (2916%num);second := (2556%num);port := (2279%num);gate := (519%num);zero := (1589%num);reset_alias := (520%num)|}.
Definition lane_3 : lane := {|reg := (356%num);width := 3;slot := 3;input0 := (3347%num);input1 := (2917%num);arb := (3250%num);arb_alias := (3249%num);head := (3054%num);enq0 := (2553%num);second_alias := (2916%num);second := (2554%num);port := (2278%num);gate := (354%num);zero := (1534%num);reset_alias := (355%num)|}.
Definition lanes := [::lane_0;lane_1;lane_2;lane_3].
Definition lane_at field position := nth lane_0 lanes (field*4+position).
Definition locations : seq (seq(nat*nat)) := [::[::(485,28);(486,119);(486,120);(488,97);(490,104);(490,105);(492,82);(494,48);(499,119);(501,83)];[::(485,28);(486,119);(486,121);(488,98);(490,104);(490,106);(492,83);(494,49);(500,46);(502,10)];[::(485,28);(486,119);(486,122);(488,99);(490,104);(490,107);(492,84);(494,50);(500,101);(502,65)];[::(485,28);(486,119);(486,123);(488,100);(490,104);(490,108);(492,85);(494,51);(501,28);(502,120)]].
Definition source_at (pos:nat*nat) := nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2.
Definition source_position_valid (pos:nat*nat) := (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree.
Lemma actual_nodes : map nodes lanes = map (map source_at) locations.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (all source_position_valid) locations=true.
Proof. vm_compute. reflexivity. Qed.
Lemma at_member field position : field < 1 -> position < 4 -> List.In (lane_at field position) lanes.
Proof.
 destruct field as [|[|[|[|[|field]]]]]; destruct position as [|[|[|[|position]]]];
 try (cbn; discriminate); intros _ _; vm_compute; tauto.
Qed.
Definition typed_fields : seq (VarOrder.T*fgtyp) := [::((3347%num),Fuint 3);((2917%num),Fuint 3)].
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
End DUTQueueFUWriteBindings.
