From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane DUTRawRegisterIndexBindings.
Module DUTImmediateLookupNodes.
Definition all_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_11561;lo_module_0_stmt_11578;lo_module_0_stmt_11562;lo_module_0_stmt_11579;lo_module_0_stmt_11595;lo_module_0_stmt_11563;lo_module_0_stmt_11580;lo_module_0_stmt_11596;lo_module_0_stmt_11564;lo_module_0_stmt_11581;lo_module_0_stmt_11597;lo_module_0_stmt_11565;lo_module_0_stmt_11582;lo_module_0_stmt_11598;lo_module_0_stmt_11566;lo_module_0_stmt_11583;lo_module_0_stmt_11599;lo_module_0_stmt_11567;lo_module_0_stmt_11584;lo_module_0_stmt_11600;lo_module_0_stmt_11568;lo_module_0_stmt_11585;lo_module_0_stmt_11601;lo_module_0_stmt_11569;lo_module_0_stmt_11586;lo_module_0_stmt_11602;lo_module_0_stmt_11570;lo_module_0_stmt_11587;lo_module_0_stmt_11603;lo_module_0_stmt_11571;lo_module_0_stmt_11588;lo_module_0_stmt_11604;lo_module_0_stmt_11572;lo_module_0_stmt_11589;lo_module_0_stmt_11605;lo_module_0_stmt_11573;lo_module_0_stmt_11590;lo_module_0_stmt_11606;lo_module_0_stmt_11574;lo_module_0_stmt_11591;lo_module_0_stmt_11607;lo_module_0_stmt_11575;lo_module_0_stmt_11592;lo_module_0_stmt_11608;lo_module_0_stmt_11576;lo_module_0_stmt_11593;lo_module_0_stmt_11609;lo_module_0_stmt_11577;lo_module_0_stmt_11594;lo_module_0_stmt_11610;lo_module_0_stmt_11611;lo_module_0_stmt_11417;lo_module_0_stmt_11423;lo_module_0_stmt_11418;lo_module_0_stmt_11424;lo_module_0_stmt_11429;lo_module_0_stmt_11419;lo_module_0_stmt_11425;lo_module_0_stmt_11430;lo_module_0_stmt_11420;lo_module_0_stmt_11426;lo_module_0_stmt_11431;lo_module_0_stmt_11421;lo_module_0_stmt_11427;lo_module_0_stmt_11432;lo_module_0_stmt_11422;lo_module_0_stmt_11428;lo_module_0_stmt_11433;lo_module_0_stmt_11612;lo_module_0_stmt_11613;lo_module_0_stmt_13108;lo_module_0_stmt_13125;lo_module_0_stmt_13109;lo_module_0_stmt_13126;lo_module_0_stmt_13142;lo_module_0_stmt_13110;lo_module_0_stmt_13127;lo_module_0_stmt_13143;lo_module_0_stmt_13111;lo_module_0_stmt_13128;lo_module_0_stmt_13144;lo_module_0_stmt_13112;lo_module_0_stmt_13129;lo_module_0_stmt_13145;lo_module_0_stmt_13113;lo_module_0_stmt_13130;lo_module_0_stmt_13146;lo_module_0_stmt_13114;lo_module_0_stmt_13131;lo_module_0_stmt_13147;lo_module_0_stmt_13115;lo_module_0_stmt_13132;lo_module_0_stmt_13148;lo_module_0_stmt_13116;lo_module_0_stmt_13133;lo_module_0_stmt_13149;lo_module_0_stmt_13117;lo_module_0_stmt_13134;lo_module_0_stmt_13150;lo_module_0_stmt_13118;lo_module_0_stmt_13135;lo_module_0_stmt_13151;lo_module_0_stmt_13119;lo_module_0_stmt_13136;lo_module_0_stmt_13152;lo_module_0_stmt_13120;lo_module_0_stmt_13137;lo_module_0_stmt_13153;lo_module_0_stmt_13121;lo_module_0_stmt_13138;lo_module_0_stmt_13154;lo_module_0_stmt_13122;lo_module_0_stmt_13139;lo_module_0_stmt_13155;lo_module_0_stmt_13123;lo_module_0_stmt_13140;lo_module_0_stmt_13156;lo_module_0_stmt_13124;lo_module_0_stmt_13141;lo_module_0_stmt_13157;lo_module_0_stmt_13158;lo_module_0_stmt_12964;lo_module_0_stmt_12970;lo_module_0_stmt_12965;lo_module_0_stmt_12971;lo_module_0_stmt_12976;lo_module_0_stmt_12966;lo_module_0_stmt_12972;lo_module_0_stmt_12977;lo_module_0_stmt_12967;lo_module_0_stmt_12973;lo_module_0_stmt_12978;lo_module_0_stmt_12968;lo_module_0_stmt_12974;lo_module_0_stmt_12979;lo_module_0_stmt_12969;lo_module_0_stmt_12975;lo_module_0_stmt_12980;lo_module_0_stmt_13159;lo_module_0_stmt_13160].
Definition locations : seq (nat*nat) := [::(90,41);(90,58);(90,42);(90,59);(90,75);(90,43);(90,60);(90,76);(90,44);(90,61);(90,77);(90,45);(90,62);(90,78);(90,46);(90,63);(90,79);(90,47);(90,64);(90,80);(90,48);(90,65);(90,81);(90,49);(90,66);(90,82);(90,50);(90,67);(90,83);(90,51);(90,68);(90,84);(90,52);(90,69);(90,85);(90,53);(90,70);(90,86);(90,54);(90,71);(90,87);(90,55);(90,72);(90,88);(90,56);(90,73);(90,89);(90,57);(90,74);(90,90);(90,91);(89,25);(89,31);(89,26);(89,32);(89,37);(89,27);(89,33);(89,38);(89,28);(89,34);(89,39);(89,29);(89,35);(89,40);(89,30);(89,36);(89,41);(90,92);(90,93);(102,52);(102,69);(102,53);(102,70);(102,86);(102,54);(102,71);(102,87);(102,55);(102,72);(102,88);(102,56);(102,73);(102,89);(102,57);(102,74);(102,90);(102,58);(102,75);(102,91);(102,59);(102,76);(102,92);(102,60);(102,77);(102,93);(102,61);(102,78);(102,94);(102,62);(102,79);(102,95);(102,63);(102,80);(102,96);(102,64);(102,81);(102,97);(102,65);(102,82);(102,98);(102,66);(102,83);(102,99);(102,67);(102,84);(102,100);(102,68);(102,85);(102,101);(102,102);(101,36);(101,42);(101,37);(101,43);(101,48);(101,38);(101,44);(101,49);(101,39);(101,45);(101,50);(101,40);(101,46);(101,51);(101,41);(101,47);(101,52);(102,103);(102,104)].
Definition source_at (pos:nat*nat) := nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2.
Definition position_valid (pos:nat*nat) := (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree.
Lemma actual_rows : all_nodes = map source_at locations.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all position_valid locations=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_only : all (fun st=>match st with Snode _ _=>true | _=>false end) all_nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma statement_member st : List.In st all_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite actual_rows. intro Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma node_equation {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) all_nodes ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) sink body.
Proof.
 intro Member. apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes.
 apply OriginalALUAssertion.snode_is_pending. exact (statement_member _ Member).
Qed.
Lemma node_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) sink body | _=>False end) all_nodes.
Proof.
 apply List.Forall_forall. intros st Member.
 have Kind:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ nodes_only Member.
 destruct st; try discriminate Kind. apply node_equation. exact Member.
Qed.
Print Assumptions node_equations.
End DUTImmediateLookupNodes.
