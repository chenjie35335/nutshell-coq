From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketWriteSemantics.
Module DUTQueuePacketWriteBindings.
Import QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Definition lane_0 : lane := {|reg := (974%num);width := 64;slot := 0;input0 := (3388%num);input1 := (2999%num);arb := (3332%num);arb_alias := (3331%num);head := (3221%num);enq0 := (2887%num);second_alias := (2998%num);second := (2888%num);port := (2445%num);gate := (972%num);zero := (1740%num);reset_alias := (973%num)|}.
Definition lane_1 : lane := {|reg := (809%num);width := 64;slot := 1;input0 := (3388%num);input1 := (2999%num);arb := (3332%num);arb_alias := (3331%num);head := (3220%num);enq0 := (2885%num);second_alias := (2998%num);second := (2886%num);port := (2444%num);gate := (807%num);zero := (1685%num);reset_alias := (808%num)|}.
Definition lane_2 : lane := {|reg := (644%num);width := 64;slot := 2;input0 := (3388%num);input1 := (2999%num);arb := (3332%num);arb_alias := (3331%num);head := (3219%num);enq0 := (2883%num);second_alias := (2998%num);second := (2884%num);port := (2443%num);gate := (642%num);zero := (1630%num);reset_alias := (643%num)|}.
Definition lane_3 : lane := {|reg := (479%num);width := 64;slot := 3;input0 := (3388%num);input1 := (2999%num);arb := (3332%num);arb_alias := (3331%num);head := (3218%num);enq0 := (2881%num);second_alias := (2998%num);second := (2882%num);port := (2442%num);gate := (477%num);zero := (1575%num);reset_alias := (478%num)|}.
Definition lane_4 : lane := {|reg := (845%num);width := 5;slot := 0;input0 := (3345%num);input1 := (2913%num);arb := (3246%num);arb_alias := (3245%num);head := (3049%num);enq0 := (2543%num);second_alias := (2912%num);second := (2544%num);port := (2273%num);gate := (843%num);zero := (1697%num);reset_alias := (844%num)|}.
Definition lane_5 : lane := {|reg := (680%num);width := 5;slot := 1;input0 := (3345%num);input1 := (2913%num);arb := (3246%num);arb_alias := (3245%num);head := (3048%num);enq0 := (2541%num);second_alias := (2912%num);second := (2542%num);port := (2272%num);gate := (678%num);zero := (1642%num);reset_alias := (679%num)|}.
Definition lane_6 : lane := {|reg := (515%num);width := 5;slot := 2;input0 := (3345%num);input1 := (2913%num);arb := (3246%num);arb_alias := (3245%num);head := (3047%num);enq0 := (2539%num);second_alias := (2912%num);second := (2540%num);port := (2271%num);gate := (513%num);zero := (1587%num);reset_alias := (514%num)|}.
Definition lane_7 : lane := {|reg := (350%num);width := 5;slot := 3;input0 := (3345%num);input1 := (2913%num);arb := (3246%num);arb_alias := (3245%num);head := (3046%num);enq0 := (2537%num);second_alias := (2912%num);second := (2538%num);port := (2270%num);gate := (348%num);zero := (1532%num);reset_alias := (349%num)|}.
Definition lane_8 : lane := {|reg := (842%num);width := 5;slot := 0;input0 := (3344%num);input1 := (2911%num);arb := (3244%num);arb_alias := (3243%num);head := (3045%num);enq0 := (2535%num);second_alias := (2910%num);second := (2536%num);port := (2269%num);gate := (840%num);zero := (1696%num);reset_alias := (841%num)|}.
Definition lane_9 : lane := {|reg := (677%num);width := 5;slot := 1;input0 := (3344%num);input1 := (2911%num);arb := (3244%num);arb_alias := (3243%num);head := (3044%num);enq0 := (2533%num);second_alias := (2910%num);second := (2534%num);port := (2268%num);gate := (675%num);zero := (1641%num);reset_alias := (676%num)|}.
Definition lane_10 : lane := {|reg := (512%num);width := 5;slot := 2;input0 := (3344%num);input1 := (2911%num);arb := (3244%num);arb_alias := (3243%num);head := (3043%num);enq0 := (2531%num);second_alias := (2910%num);second := (2532%num);port := (2267%num);gate := (510%num);zero := (1586%num);reset_alias := (511%num)|}.
Definition lane_11 : lane := {|reg := (347%num);width := 5;slot := 3;input0 := (3344%num);input1 := (2911%num);arb := (3244%num);arb_alias := (3243%num);head := (3042%num);enq0 := (2529%num);second_alias := (2910%num);second := (2530%num);port := (2266%num);gate := (345%num);zero := (1531%num);reset_alias := (346%num)|}.
Definition lane_12 : lane := {|reg := (857%num);width := 1;slot := 0;input0 := (3349%num);input1 := (2921%num);arb := (3254%num);arb_alias := (3253%num);head := (3065%num);enq0 := (2575%num);second_alias := (2920%num);second := (2576%num);port := (2289%num);gate := (855%num);zero := (1701%num);reset_alias := (856%num)|}.
Definition lane_13 : lane := {|reg := (692%num);width := 1;slot := 1;input0 := (3349%num);input1 := (2921%num);arb := (3254%num);arb_alias := (3253%num);head := (3064%num);enq0 := (2573%num);second_alias := (2920%num);second := (2574%num);port := (2288%num);gate := (690%num);zero := (1646%num);reset_alias := (691%num)|}.
Definition lane_14 : lane := {|reg := (527%num);width := 1;slot := 2;input0 := (3349%num);input1 := (2921%num);arb := (3254%num);arb_alias := (3253%num);head := (3063%num);enq0 := (2571%num);second_alias := (2920%num);second := (2572%num);port := (2287%num);gate := (525%num);zero := (1591%num);reset_alias := (526%num)|}.
Definition lane_15 : lane := {|reg := (362%num);width := 1;slot := 3;input0 := (3349%num);input1 := (2921%num);arb := (3254%num);arb_alias := (3253%num);head := (3062%num);enq0 := (2569%num);second_alias := (2920%num);second := (2570%num);port := (2286%num);gate := (360%num);zero := (1536%num);reset_alias := (361%num)|}.
Definition lane_16 : lane := {|reg := (854%num);width := 1;slot := 0;input0 := (3348%num);input1 := (2919%num);arb := (3252%num);arb_alias := (3251%num);head := (3061%num);enq0 := (2567%num);second_alias := (2918%num);second := (2568%num);port := (2285%num);gate := (852%num);zero := (1700%num);reset_alias := (853%num)|}.
Definition lane_17 : lane := {|reg := (689%num);width := 1;slot := 1;input0 := (3348%num);input1 := (2919%num);arb := (3252%num);arb_alias := (3251%num);head := (3060%num);enq0 := (2565%num);second_alias := (2918%num);second := (2566%num);port := (2284%num);gate := (687%num);zero := (1645%num);reset_alias := (688%num)|}.
Definition lane_18 : lane := {|reg := (524%num);width := 1;slot := 2;input0 := (3348%num);input1 := (2919%num);arb := (3252%num);arb_alias := (3251%num);head := (3059%num);enq0 := (2563%num);second_alias := (2918%num);second := (2564%num);port := (2283%num);gate := (522%num);zero := (1590%num);reset_alias := (523%num)|}.
Definition lane_19 : lane := {|reg := (359%num);width := 1;slot := 3;input0 := (3348%num);input1 := (2919%num);arb := (3252%num);arb_alias := (3251%num);head := (3058%num);enq0 := (2561%num);second_alias := (2918%num);second := (2562%num);port := (2282%num);gate := (357%num);zero := (1535%num);reset_alias := (358%num)|}.
Definition lanes := [::lane_0;lane_1;lane_2;lane_3;lane_4;lane_5;lane_6;lane_7;lane_8;lane_9;lane_10;lane_11;lane_12;lane_13;lane_14;lane_15;lane_16;lane_17;lane_18;lane_19].
Definition lane_at field position := nth lane_0 lanes (field*4+position).
Definition locations : seq (seq(nat*nat)) := [::[::(484,115);(485,42);(485,43);(487,61);(489,27);(489,28);(491,46);(493,12);(499,78);(501,42)];[::(484,115);(485,42);(485,44);(487,62);(489,27);(489,29);(491,47);(493,13);(500,5);(501,97)];[::(484,115);(485,42);(485,45);(487,63);(489,27);(489,30);(491,48);(493,14);(500,60);(502,24)];[::(484,115);(485,42);(485,46);(487,64);(489,27);(489,31);(491,49);(493,15);(500,115);(502,79)];[::(485,30);(487,1);(487,2);(488,105);(490,114);(490,115);(492,90);(494,56);(499,121);(501,85)];[::(485,30);(487,1);(487,3);(488,106);(490,114);(490,116);(492,91);(494,57);(500,48);(502,12)];[::(485,30);(487,1);(487,4);(488,107);(490,114);(490,117);(492,92);(494,58);(500,103);(502,67)];[::(485,30);(487,1);(487,5);(488,108);(490,114);(490,118);(492,93);(494,59);(501,30);(502,122)];[::(485,31);(487,6);(487,7);(488,109);(490,119);(490,120);(492,94);(494,60);(499,122);(501,86)];[::(485,31);(487,6);(487,8);(488,110);(490,119);(490,121);(492,95);(494,61);(500,49);(502,13)];[::(485,31);(487,6);(487,9);(488,111);(490,119);(490,122);(492,96);(494,62);(500,104);(502,68)];[::(485,31);(487,6);(487,10);(488,112);(490,119);(490,123);(492,97);(494,63);(501,31);(502,123)];[::(485,26);(486,109);(486,110);(488,89);(490,94);(490,95);(492,74);(494,40);(499,117);(501,81)];[::(485,26);(486,109);(486,111);(488,90);(490,94);(490,96);(492,75);(494,41);(500,44);(502,8)];[::(485,26);(486,109);(486,112);(488,91);(490,94);(490,97);(492,76);(494,42);(500,99);(502,63)];[::(485,26);(486,109);(486,113);(488,92);(490,94);(490,98);(492,77);(494,43);(501,26);(502,118)];[::(485,27);(486,114);(486,115);(488,93);(490,99);(490,100);(492,78);(494,44);(499,118);(501,82)];[::(485,27);(486,114);(486,116);(488,94);(490,99);(490,101);(492,79);(494,45);(500,45);(502,9)];[::(485,27);(486,114);(486,117);(488,95);(490,99);(490,102);(492,80);(494,46);(500,100);(502,64)];[::(485,27);(486,114);(486,118);(488,96);(490,99);(490,103);(492,81);(494,47);(501,27);(502,119)]].
Definition source_at (pos:nat*nat) := nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2.
Definition source_position_valid (pos:nat*nat) := (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree.
Lemma actual_nodes : map nodes lanes = map (map source_at) locations.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (all source_position_valid) locations=true.
Proof. vm_compute. reflexivity. Qed.
Lemma at_member field position : field < 5 -> position < 4 -> List.In (lane_at field position) lanes.
Proof.
 destruct field as [|[|[|[|[|field]]]]]; destruct position as [|[|[|[|position]]]];
 try (cbn; discriminate); intros _ _; vm_compute; tauto.
Qed.
Definition typed_fields : seq (VarOrder.T*fgtyp) := [::(3388%num,Fuint 64);(3345%num,Fuint 5);(3344%num,Fuint 5);(3349%num,Fuint 1);(3348%num,Fuint 1);(2999%num,Fuint 64);(2913%num,Fuint 5);(2911%num,Fuint 5);(2921%num,Fuint 1);(2919%num,Fuint 1)].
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
End DUTQueuePacketWriteBindings.
