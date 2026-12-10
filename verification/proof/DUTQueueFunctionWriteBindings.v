From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketWriteSemantics.
Module DUTQueueFunctionWriteBindings.
Import QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Definition lane_0 : lane := {|reg := (848%num);width := 7;slot := 0;input0 := (3346%num);input1 := (2915%num);arb := (3248%num);arb_alias := (3247%num);head := (3053%num);enq0 := (2551%num);second_alias := (2914%num);second := (2552%num);port := (2277%num);gate := (846%num);zero := (1698%num);reset_alias := (847%num)|}.
Definition lane_1 : lane := {|reg := (683%num);width := 7;slot := 1;input0 := (3346%num);input1 := (2915%num);arb := (3248%num);arb_alias := (3247%num);head := (3052%num);enq0 := (2549%num);second_alias := (2914%num);second := (2550%num);port := (2276%num);gate := (681%num);zero := (1643%num);reset_alias := (682%num)|}.
Definition lane_2 : lane := {|reg := (518%num);width := 7;slot := 2;input0 := (3346%num);input1 := (2915%num);arb := (3248%num);arb_alias := (3247%num);head := (3051%num);enq0 := (2547%num);second_alias := (2914%num);second := (2548%num);port := (2275%num);gate := (516%num);zero := (1588%num);reset_alias := (517%num)|}.
Definition lane_3 : lane := {|reg := (353%num);width := 7;slot := 3;input0 := (3346%num);input1 := (2915%num);arb := (3248%num);arb_alias := (3247%num);head := (3050%num);enq0 := (2545%num);second_alias := (2914%num);second := (2546%num);port := (2274%num);gate := (351%num);zero := (1533%num);reset_alias := (352%num)|}.
Definition lanes := [::lane_0;lane_1;lane_2;lane_3].
Definition lane_at field position := nth lane_0 lanes (field*4+position).
Definition locations : seq (seq(nat*nat)) := [::[::(485,29);(486,124);(486,125);(488,101);(490,109);(490,110);(492,86);(494,52);(499,120);(501,84)];[::(485,29);(486,124);(486,126);(488,102);(490,109);(490,111);(492,87);(494,53);(500,47);(502,11)];[::(485,29);(486,124);(486,127);(488,103);(490,109);(490,112);(492,88);(494,54);(500,102);(502,66)];[::(485,29);(486,124);(487,0);(488,104);(490,109);(490,113);(492,89);(494,55);(501,29);(502,121)]].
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
Definition typed_fields : seq (VarOrder.T*fgtyp) := [::((3346%num),Fuint 7);((2915%num),Fuint 7)].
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
End DUTQueueFunctionWriteBindings.
