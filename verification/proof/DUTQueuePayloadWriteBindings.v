From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketWriteSemantics.
Module DUTQueuePayloadWriteBindings.
Import QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Definition lane_0 : lane := {|reg := (971%num);width := 39;slot := 0;input0 := (3387%num);input1 := (2997%num);arb := (3330%num);arb_alias := (3329%num);head := (3217%num);enq0 := (2879%num);second_alias := (2996%num);second := (2880%num);port := (2441%num);gate := (969%num);zero := (1739%num);reset_alias := (970%num)|}.
Definition lane_1 : lane := {|reg := (806%num);width := 39;slot := 1;input0 := (3387%num);input1 := (2997%num);arb := (3330%num);arb_alias := (3329%num);head := (3216%num);enq0 := (2877%num);second_alias := (2996%num);second := (2878%num);port := (2440%num);gate := (804%num);zero := (1684%num);reset_alias := (805%num)|}.
Definition lane_2 : lane := {|reg := (641%num);width := 39;slot := 2;input0 := (3387%num);input1 := (2997%num);arb := (3330%num);arb_alias := (3329%num);head := (3215%num);enq0 := (2875%num);second_alias := (2996%num);second := (2876%num);port := (2439%num);gate := (639%num);zero := (1629%num);reset_alias := (640%num)|}.
Definition lane_3 : lane := {|reg := (476%num);width := 39;slot := 3;input0 := (3387%num);input1 := (2997%num);arb := (3330%num);arb_alias := (3329%num);head := (3214%num);enq0 := (2873%num);second_alias := (2996%num);second := (2874%num);port := (2438%num);gate := (474%num);zero := (1574%num);reset_alias := (475%num)|}.
Definition lane_4 : lane := {|reg := (812%num);width := 64;slot := 0;input0 := (3333%num);input1 := (2891%num);arb := (3224%num);arb_alias := (3222%num);head := (3005%num);enq0 := (2455%num);second_alias := (2889%num);second := (2456%num);port := (2229%num);gate := (810%num);zero := (1686%num);reset_alias := (811%num)|}.
Definition lane_5 : lane := {|reg := (647%num);width := 64;slot := 1;input0 := (3333%num);input1 := (2891%num);arb := (3224%num);arb_alias := (3222%num);head := (3004%num);enq0 := (2453%num);second_alias := (2889%num);second := (2454%num);port := (2228%num);gate := (645%num);zero := (1631%num);reset_alias := (646%num)|}.
Definition lane_6 : lane := {|reg := (482%num);width := 64;slot := 2;input0 := (3333%num);input1 := (2891%num);arb := (3224%num);arb_alias := (3222%num);head := (3003%num);enq0 := (2451%num);second_alias := (2889%num);second := (2452%num);port := (2227%num);gate := (480%num);zero := (1576%num);reset_alias := (481%num)|}.
Definition lane_7 : lane := {|reg := (317%num);width := 64;slot := 3;input0 := (3333%num);input1 := (2891%num);arb := (3224%num);arb_alias := (3222%num);head := (3001%num);enq0 := (2448%num);second_alias := (2889%num);second := (2449%num);port := (2226%num);gate := (315%num);zero := (1521%num);reset_alias := (316%num)|}.
Definition lanes := [::lane_0;lane_1;lane_2;lane_3;lane_4;lane_5;lane_6;lane_7].
Definition lane_at field position := nth lane_0 lanes (field*4+position).
Definition locations : seq (seq(nat*nat)) := [::[::(484,116);(485,47);(485,48);(487,65);(489,32);(489,33);(491,50);(493,16);(499,79);(501,43)];[::(484,116);(485,47);(485,49);(487,66);(489,32);(489,34);(491,51);(493,17);(500,6);(501,98)];[::(484,116);(485,47);(485,50);(487,67);(489,32);(489,35);(491,52);(493,18);(500,61);(502,25)];[::(484,116);(485,47);(485,51);(487,68);(489,32);(489,36);(491,53);(493,19);(500,116);(502,80)];[::(485,41);(487,56);(487,57);(489,21);(491,41);(491,42);(493,6);(494,100);(500,4);(501,96)];[::(485,41);(487,56);(487,58);(489,22);(491,41);(491,43);(493,7);(494,101);(500,59);(502,23)];[::(485,41);(487,56);(487,59);(489,23);(491,41);(491,44);(493,8);(494,102);(500,114);(502,78)];[::(485,41);(487,56);(487,60);(489,24);(491,41);(491,45);(493,9);(494,103);(501,41);(503,5)]].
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
Definition typed_fields : seq (VarOrder.T*fgtyp) := [::((3387%num),Fuint 39);((2997%num),Fuint 39);((3333%num),Fuint 64);((2891%num),Fuint 64)].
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
End DUTQueuePayloadWriteBindings.
