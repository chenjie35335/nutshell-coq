From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane.
Module DUTRawRegisterIndexBindings.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_11274;lo_module_0_stmt_11208;lo_module_0_stmt_11275;lo_module_0_stmt_11286;lo_module_0_stmt_11209;lo_module_0_stmt_11276;lo_module_0_stmt_11287;lo_module_0_stmt_11210;lo_module_0_stmt_11277;lo_module_0_stmt_11288;lo_module_0_stmt_11211;lo_module_0_stmt_11278;lo_module_0_stmt_11289;lo_module_0_stmt_11212;lo_module_0_stmt_11279;lo_module_0_stmt_11290;lo_module_0_stmt_11222;lo_module_0_stmt_11223;lo_module_0_stmt_11230;lo_module_0_stmt_11224;lo_module_0_stmt_11231;lo_module_0_stmt_11225;lo_module_0_stmt_11232;lo_module_0_stmt_11226;lo_module_0_stmt_11233;lo_module_0_stmt_11227;lo_module_0_stmt_11234;lo_module_0_stmt_11228;lo_module_0_stmt_11235;lo_module_0_stmt_11229;lo_module_0_stmt_11236;lo_module_0_stmt_11280;lo_module_0_stmt_11281;lo_module_0_stmt_11291;lo_module_0_stmt_11246;lo_module_0_stmt_11247;lo_module_0_stmt_11254;lo_module_0_stmt_11248;lo_module_0_stmt_11255;lo_module_0_stmt_11249;lo_module_0_stmt_11256;lo_module_0_stmt_11250;lo_module_0_stmt_11257;lo_module_0_stmt_11251;lo_module_0_stmt_11258;lo_module_0_stmt_11252;lo_module_0_stmt_11259;lo_module_0_stmt_11253;lo_module_0_stmt_11260;lo_module_0_stmt_11282;lo_module_0_stmt_11283;lo_module_0_stmt_11292;lo_module_0_stmt_11284;lo_module_0_stmt_11293;lo_module_0_stmt_11285;lo_module_0_stmt_11294;lo_module_0_stmt_11353;lo_module_0_stmt_11305;lo_module_0_stmt_11306;lo_module_0_stmt_11315;lo_module_0_stmt_11307;lo_module_0_stmt_11316;lo_module_0_stmt_11308;lo_module_0_stmt_11317;lo_module_0_stmt_11309;lo_module_0_stmt_11318;lo_module_0_stmt_11310;lo_module_0_stmt_11319;lo_module_0_stmt_11311;lo_module_0_stmt_11320;lo_module_0_stmt_11312;lo_module_0_stmt_11321;lo_module_0_stmt_11313;lo_module_0_stmt_11322;lo_module_0_stmt_11314;lo_module_0_stmt_11323;lo_module_0_stmt_11355;lo_module_0_stmt_11354;lo_module_0_stmt_11356;lo_module_0_stmt_11361;lo_module_0_stmt_11364;lo_module_0_stmt_12821;lo_module_0_stmt_12755;lo_module_0_stmt_12822;lo_module_0_stmt_12833;lo_module_0_stmt_12756;lo_module_0_stmt_12823;lo_module_0_stmt_12834;lo_module_0_stmt_12757;lo_module_0_stmt_12824;lo_module_0_stmt_12835;lo_module_0_stmt_12758;lo_module_0_stmt_12825;lo_module_0_stmt_12836;lo_module_0_stmt_12759;lo_module_0_stmt_12826;lo_module_0_stmt_12837;lo_module_0_stmt_12769;lo_module_0_stmt_12770;lo_module_0_stmt_12777;lo_module_0_stmt_12771;lo_module_0_stmt_12778;lo_module_0_stmt_12772;lo_module_0_stmt_12779;lo_module_0_stmt_12773;lo_module_0_stmt_12780;lo_module_0_stmt_12774;lo_module_0_stmt_12781;lo_module_0_stmt_12775;lo_module_0_stmt_12782;lo_module_0_stmt_12776;lo_module_0_stmt_12783;lo_module_0_stmt_12827;lo_module_0_stmt_12828;lo_module_0_stmt_12838;lo_module_0_stmt_12793;lo_module_0_stmt_12794;lo_module_0_stmt_12801;lo_module_0_stmt_12795;lo_module_0_stmt_12802;lo_module_0_stmt_12796;lo_module_0_stmt_12803;lo_module_0_stmt_12797;lo_module_0_stmt_12804;lo_module_0_stmt_12798;lo_module_0_stmt_12805;lo_module_0_stmt_12799;lo_module_0_stmt_12806;lo_module_0_stmt_12800;lo_module_0_stmt_12807;lo_module_0_stmt_12829;lo_module_0_stmt_12830;lo_module_0_stmt_12839;lo_module_0_stmt_12831;lo_module_0_stmt_12840;lo_module_0_stmt_12832;lo_module_0_stmt_12841;lo_module_0_stmt_12900;lo_module_0_stmt_12852;lo_module_0_stmt_12853;lo_module_0_stmt_12862;lo_module_0_stmt_12854;lo_module_0_stmt_12863;lo_module_0_stmt_12855;lo_module_0_stmt_12864;lo_module_0_stmt_12856;lo_module_0_stmt_12865;lo_module_0_stmt_12857;lo_module_0_stmt_12866;lo_module_0_stmt_12858;lo_module_0_stmt_12867;lo_module_0_stmt_12859;lo_module_0_stmt_12868;lo_module_0_stmt_12860;lo_module_0_stmt_12869;lo_module_0_stmt_12861;lo_module_0_stmt_12870;lo_module_0_stmt_12902;lo_module_0_stmt_12901;lo_module_0_stmt_12903;lo_module_0_stmt_12908;lo_module_0_stmt_12911;lo_module_0_stmt_10963;lo_module_0_stmt_12510;lo_module_0_stmt_11360;lo_module_0_stmt_11363;lo_module_0_stmt_12907;lo_module_0_stmt_12910;lo_module_0_stmt_11170;lo_module_0_stmt_11171;lo_module_0_stmt_11178;lo_module_0_stmt_11172;lo_module_0_stmt_11179;lo_module_0_stmt_11173;lo_module_0_stmt_11180;lo_module_0_stmt_11174;lo_module_0_stmt_11181;lo_module_0_stmt_11175;lo_module_0_stmt_11182;lo_module_0_stmt_11176;lo_module_0_stmt_11183;lo_module_0_stmt_11177;lo_module_0_stmt_11184;lo_module_0_stmt_11359;lo_module_0_stmt_11193;lo_module_0_stmt_11194;lo_module_0_stmt_11201;lo_module_0_stmt_11195;lo_module_0_stmt_11202;lo_module_0_stmt_11196;lo_module_0_stmt_11203;lo_module_0_stmt_11197;lo_module_0_stmt_11204;lo_module_0_stmt_11198;lo_module_0_stmt_11205;lo_module_0_stmt_11199;lo_module_0_stmt_11206;lo_module_0_stmt_11200;lo_module_0_stmt_11207;lo_module_0_stmt_11362;lo_module_0_stmt_12717;lo_module_0_stmt_12718;lo_module_0_stmt_12725;lo_module_0_stmt_12719;lo_module_0_stmt_12726;lo_module_0_stmt_12720;lo_module_0_stmt_12727;lo_module_0_stmt_12721;lo_module_0_stmt_12728;lo_module_0_stmt_12722;lo_module_0_stmt_12729;lo_module_0_stmt_12723;lo_module_0_stmt_12730;lo_module_0_stmt_12724;lo_module_0_stmt_12731;lo_module_0_stmt_12906;lo_module_0_stmt_12740;lo_module_0_stmt_12741;lo_module_0_stmt_12748;lo_module_0_stmt_12742;lo_module_0_stmt_12749;lo_module_0_stmt_12743;lo_module_0_stmt_12750;lo_module_0_stmt_12744;lo_module_0_stmt_12751;lo_module_0_stmt_12745;lo_module_0_stmt_12752;lo_module_0_stmt_12746;lo_module_0_stmt_12753;lo_module_0_stmt_12747;lo_module_0_stmt_12754;lo_module_0_stmt_12909;lo_module_0_stmt_10962;lo_module_0_stmt_12509].
Definition connections : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_15457;lo_module_0_stmt_13324;lo_module_0_stmt_11715;lo_module_0_stmt_15513;lo_module_0_stmt_13380;lo_module_0_stmt_13262;lo_module_0_stmt_15500;lo_module_0_stmt_13367;lo_module_0_stmt_11758;lo_module_0_stmt_15501;lo_module_0_stmt_13368;lo_module_0_stmt_11759;lo_module_0_stmt_15556;lo_module_0_stmt_13423;lo_module_0_stmt_13305;lo_module_0_stmt_15557;lo_module_0_stmt_13424;lo_module_0_stmt_13306].
Definition locations := [::(88,10);(87,72);(88,11);(88,22);(87,73);(88,12);(88,23);(87,74);(88,13);(88,24);(87,75);(88,14);(88,25);(87,76);(88,15);(88,26);(87,86);(87,87);(87,94);(87,88);(87,95);(87,89);(87,96);(87,90);(87,97);(87,91);(87,98);(87,92);(87,99);(87,93);(87,100);(88,16);(88,17);(88,27);(87,110);(87,111);(87,118);(87,112);(87,119);(87,113);(87,120);(87,114);(87,121);(87,115);(87,122);(87,116);(87,123);(87,117);(87,124);(88,18);(88,19);(88,28);(88,20);(88,29);(88,21);(88,30);(88,89);(88,41);(88,42);(88,51);(88,43);(88,52);(88,44);(88,53);(88,45);(88,54);(88,46);(88,55);(88,47);(88,56);(88,48);(88,57);(88,49);(88,58);(88,50);(88,59);(88,91);(88,90);(88,92);(88,97);(88,100);(100,21);(99,83);(100,22);(100,33);(99,84);(100,23);(100,34);(99,85);(100,24);(100,35);(99,86);(100,25);(100,36);(99,87);(100,26);(100,37);(99,97);(99,98);(99,105);(99,99);(99,106);(99,100);(99,107);(99,101);(99,108);(99,102);(99,109);(99,103);(99,110);(99,104);(99,111);(100,27);(100,28);(100,38);(99,121);(99,122);(100,1);(99,123);(100,2);(99,124);(100,3);(99,125);(100,4);(99,126);(100,5);(99,127);(100,6);(100,0);(100,7);(100,29);(100,30);(100,39);(100,31);(100,40);(100,32);(100,41);(100,100);(100,52);(100,53);(100,62);(100,54);(100,63);(100,55);(100,64);(100,56);(100,65);(100,57);(100,66);(100,58);(100,67);(100,59);(100,68);(100,60);(100,69);(100,61);(100,70);(100,102);(100,101);(100,103);(100,108);(100,111);(85,83);(97,94);(88,96);(88,99);(100,107);(100,110);(87,34);(87,35);(87,42);(87,36);(87,43);(87,37);(87,44);(87,38);(87,45);(87,39);(87,46);(87,40);(87,47);(87,41);(87,48);(88,95);(87,57);(87,58);(87,65);(87,59);(87,66);(87,60);(87,67);(87,61);(87,68);(87,62);(87,69);(87,63);(87,70);(87,64);(87,71);(88,98);(99,45);(99,46);(99,53);(99,47);(99,54);(99,48);(99,55);(99,49);(99,56);(99,50);(99,57);(99,51);(99,58);(99,52);(99,59);(100,106);(99,68);(99,69);(99,76);(99,70);(99,77);(99,71);(99,78);(99,72);(99,79);(99,73);(99,80);(99,74);(99,81);(99,75);(99,82);(100,109);(85,82);(97,93);(120,97);(104,12);(91,67);(121,25);(104,68);(103,78);(121,12);(104,55);(91,110);(121,13);(104,56);(91,111);(121,68);(104,111);(103,121);(121,69);(104,112);(103,122)].
Definition source_at (pos:nat*nat) := nth (@Sskip VarOrder.T) (segment_source_table pos.1) pos.2.
Definition position_valid (pos:nat*nat) := (pos.2 < size (segment_source_table pos.1)) && type_source_has_leaf pos.1 segment_source_tree.
Lemma actual_rows : nodes ++ connections = map source_at locations.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all position_valid locations=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_filters : all x0_pending_filter (nodes ++ connections)=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T*fgtyp) := [::(3388%num,Fuint 64);(46710%num,Fuint 64);(48504%num,Fuint 64);(2999%num,Fuint 64);(46654%num,Fuint 64);(48448%num,Fuint 64);(3345%num,Fuint 5);(46667%num,Fuint 5);(48461%num,Fuint 5);(3344%num,Fuint 5);(46666%num,Fuint 5);(48460%num,Fuint 5);(2913%num,Fuint 5);(46611%num,Fuint 5);(48405%num,Fuint 5);(2911%num,Fuint 5);(46610%num,Fuint 5);(48404%num,Fuint 5);(48390%num,Fuint 64);(48345%num,Fuint 64)].
Lemma initial_types : all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields -> TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intro Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma statement_member st : List.In st (nodes ++ connections) -> List.In st lo_module_0_stmts.
Proof.
 rewrite actual_rows. intro Member.
 apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 move/andP:Valid=>[Bound Has]. rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree position.1 Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st (nodes ++ connections) -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intro Member. have Full:=statement_member st Member.
 have Kept:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. exact (conj Full Kept).
Qed.
Lemma node_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode id body=>LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) id body | _=>False end) nodes.
Proof.
 apply List.Forall_forall. intros st Member.
 have Pending:List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply statement_pending. apply List.in_or_app. left. exact Member. }
 have Only:all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true by vm_compute.
 have IsNode:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Only Member.
 destruct st; try discriminate IsNode.
 exact (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Definition targets5 : seq VarOrder.T := [::50269%num;50266%num;50268%num;50265%num;50003%num;50257%num;49907%num;49906%num;48884%num;48881%num;48883%num;48880%num;48618%num;48872%num;48521%num;48520%num].
Lemma certificate5 : check_type_targets targets5 (Fuint 5) (propagate_node_types nodes (frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_type5 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets5 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 apply (checked_type_targets_sound [::] nodes targets5 (Fuint 5) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - exact (formal_node_equations_give_type_equations choices phase [::] _ _ nodes (node_equations view)).
 - exact certificate5.
Qed.
Definition targets1 : seq VarOrder.T := [::50011%num;48626%num;50260%num;50258%num;48875%num;48873%num;49987%num;49910%num;48602%num;48524%num].
Lemma certificate1 : check_type_targets targets1 (Fuint 1) (propagate_node_types nodes (frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets1 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply (checked_type_targets_sound [::] nodes targets1 (Fuint 1) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - exact (formal_node_equations_give_type_equations choices phase [::] _ _ nodes (node_equations view)).
 - exact certificate1.
Qed.
Definition targets2 : seq VarOrder.T := [::50651%num;49266%num].
Lemma certificate2 : check_type_targets targets2 (Fuint 2) (propagate_node_types nodes (frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_type2 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets2 -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof.
 apply (checked_type_targets_sound [::] nodes targets2 (Fuint 2) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - exact (formal_node_equations_give_type_equations choices phase [::] _ _ nodes (node_equations view)).
 - exact certificate2.
Qed.
Print Assumptions field_type.
Print Assumptions node_type5.
Print Assumptions node_type1.
End DUTRawRegisterIndexBindings.
