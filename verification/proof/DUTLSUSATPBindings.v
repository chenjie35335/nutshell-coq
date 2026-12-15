From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTLSUSATPBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(7967%num,Fuint 3);(41541%num,Fuint 64);(41907%num,Fuint 64);(41867%num,Fuint 64);(41855%num,Fuint 64);(41861%num,Fuint 64);(41869%num,Fuint 64);(41893%num,Fuint 64);(41875%num,Fuint 64);(41873%num,Fuint 64);(41883%num,Fuint 64);(41895%num,Fuint 64);(41909%num,Fuint 64);(41887%num,Fuint 64);(41901%num,Fuint 64);(41897%num,Fuint 64);(41956%num,Fuint 64);(41851%num,Fuint 64);(41871%num,Fuint 64);(41911%num,Fuint 64);(41958%num,Fuint 64);(41857%num,Fuint 64);(41954%num,Fuint 64);(41859%num,Fuint 64);(41891%num,Fuint 64);(41853%num,Fuint 64);(41905%num,Fuint 64);(41863%num,Fuint 64);(41899%num,Fuint 64);(41903%num,Fuint 64);(41885%num,Fuint 64);(41881%num,Fuint 64);(41879%num,Fuint 64);(41865%num,Fuint 64);(41877%num,Fuint 64);(41543%num,Fuint 1);(8009%num,Fuint 1);(41544%num,Fuint 1);(8010%num,Fuint 1);(1297%num,Fuint 1);(107%num,Fuint 1);(3603%num,Fuint 64);(67%num,Fuint 64);(1755%num,Fuint 64);(8157%num,Fuint 64);(41676%num,Fuint 64)].
Lemma initial_types : all OX_T.wire_initial_check wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_full : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_pending : all (fun kv=>all (OX_X.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) wires = true.
Proof.
 apply (@OX_T.all_implication (VarOrder.T * fgtyp)
  (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts)
  (fun kv=>all (OX_X.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) wires); [|exact outside_full].
 intros kv Outside. unfold firrtl.LoCircuit.LoCircuit.pending.
 exact (@OX_T.all_filter_preserve firrtl.LoCircuit.LoCircuit.stmt (OX_X.type_node_outside kv.1) _ lo_module_0_stmts Outside).
Qed.
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19284;lo_module_0_stmt_19070;lo_module_0_stmt_19124;lo_module_0_stmt_19125;lo_module_0_stmt_19068;lo_module_0_stmt_19127;lo_module_0_stmt_19128;lo_module_0_stmt_19129;lo_module_0_stmt_19115;lo_module_0_stmt_19131;lo_module_0_stmt_19132;lo_module_0_stmt_19133;lo_module_0_stmt_19109;lo_module_0_stmt_19135;lo_module_0_stmt_19136;lo_module_0_stmt_19137;lo_module_0_stmt_19037;lo_module_0_stmt_19139;lo_module_0_stmt_19140;lo_module_0_stmt_19141;lo_module_0_stmt_19076;lo_module_0_stmt_19143;lo_module_0_stmt_19144;lo_module_0_stmt_19145;lo_module_0_stmt_19033;lo_module_0_stmt_19147;lo_module_0_stmt_19148;lo_module_0_stmt_19149;lo_module_0_stmt_19039;lo_module_0_stmt_19151;lo_module_0_stmt_19152;lo_module_0_stmt_19153;lo_module_0_stmt_19089;lo_module_0_stmt_19155;lo_module_0_stmt_19156;lo_module_0_stmt_19157;lo_module_0_stmt_19083;lo_module_0_stmt_19159;lo_module_0_stmt_19160;lo_module_0_stmt_19161;lo_module_0_stmt_19069;lo_module_0_stmt_19163;lo_module_0_stmt_19164;lo_module_0_stmt_19165;lo_module_0_stmt_19167;lo_module_0_stmt_19168;lo_module_0_stmt_19169;lo_module_0_stmt_18940;lo_module_0_stmt_19060;lo_module_0_stmt_18939;lo_module_0_stmt_19061;lo_module_0_stmt_19062;lo_module_0_stmt_18938;lo_module_0_stmt_19063;lo_module_0_stmt_19064;lo_module_0_stmt_18937;lo_module_0_stmt_19055;lo_module_0_stmt_18936;lo_module_0_stmt_19056;lo_module_0_stmt_19057;lo_module_0_stmt_18935;lo_module_0_stmt_19058;lo_module_0_stmt_19059;lo_module_0_stmt_19065;lo_module_0_stmt_18934;lo_module_0_stmt_19049;lo_module_0_stmt_18933;lo_module_0_stmt_19050;lo_module_0_stmt_19051;lo_module_0_stmt_18932;lo_module_0_stmt_19052;lo_module_0_stmt_19053;lo_module_0_stmt_18931;lo_module_0_stmt_19044;lo_module_0_stmt_18930;lo_module_0_stmt_19045;lo_module_0_stmt_19046;lo_module_0_stmt_18929;lo_module_0_stmt_19047;lo_module_0_stmt_19048;lo_module_0_stmt_19054;lo_module_0_stmt_19066;lo_module_0_stmt_19171;lo_module_0_stmt_19172;lo_module_0_stmt_19173;lo_module_0_stmt_18997;lo_module_0_stmt_19175;lo_module_0_stmt_19176;lo_module_0_stmt_19177;lo_module_0_stmt_19081;lo_module_0_stmt_19179;lo_module_0_stmt_19180;lo_module_0_stmt_19181;lo_module_0_stmt_19079;lo_module_0_stmt_19183;lo_module_0_stmt_19184;lo_module_0_stmt_19185;lo_module_0_stmt_19020;lo_module_0_stmt_19187;lo_module_0_stmt_19188;lo_module_0_stmt_19189;lo_module_0_stmt_19119;lo_module_0_stmt_19191;lo_module_0_stmt_19192;lo_module_0_stmt_19193;lo_module_0_stmt_19043;lo_module_0_stmt_19195;lo_module_0_stmt_19196;lo_module_0_stmt_19197;lo_module_0_stmt_19075;lo_module_0_stmt_19199;lo_module_0_stmt_19200;lo_module_0_stmt_19201;lo_module_0_stmt_19073;lo_module_0_stmt_19203;lo_module_0_stmt_19204;lo_module_0_stmt_19205;lo_module_0_stmt_19018;lo_module_0_stmt_19207;lo_module_0_stmt_19208;lo_module_0_stmt_19209;lo_module_0_stmt_19113;lo_module_0_stmt_19211;lo_module_0_stmt_19212;lo_module_0_stmt_19213;lo_module_0_stmt_19099;lo_module_0_stmt_19100;lo_module_0_stmt_19097;lo_module_0_stmt_19098;lo_module_0_stmt_19101;lo_module_0_stmt_19094;lo_module_0_stmt_19095;lo_module_0_stmt_19092;lo_module_0_stmt_19093;lo_module_0_stmt_19096;lo_module_0_stmt_19102;lo_module_0_stmt_19103;lo_module_0_stmt_19215;lo_module_0_stmt_19216;lo_module_0_stmt_19217;lo_module_0_stmt_19022;lo_module_0_stmt_19219;lo_module_0_stmt_19220;lo_module_0_stmt_19221;lo_module_0_stmt_19111;lo_module_0_stmt_19223;lo_module_0_stmt_19224;lo_module_0_stmt_19225;lo_module_0_stmt_19077;lo_module_0_stmt_19227;lo_module_0_stmt_19228;lo_module_0_stmt_19229;lo_module_0_stmt_19117;lo_module_0_stmt_19231;lo_module_0_stmt_19232;lo_module_0_stmt_19233;lo_module_0_stmt_19071;lo_module_0_stmt_19235;lo_module_0_stmt_19236;lo_module_0_stmt_19237;lo_module_0_stmt_19107;lo_module_0_stmt_19239;lo_module_0_stmt_19240;lo_module_0_stmt_19241;lo_module_0_stmt_19085;lo_module_0_stmt_19243;lo_module_0_stmt_19244;lo_module_0_stmt_19245;lo_module_0_stmt_19072;lo_module_0_stmt_19247;lo_module_0_stmt_19248;lo_module_0_stmt_19249;lo_module_0_stmt_19087;lo_module_0_stmt_19251;lo_module_0_stmt_19252;lo_module_0_stmt_19253;lo_module_0_stmt_19091;lo_module_0_stmt_19255;lo_module_0_stmt_19256;lo_module_0_stmt_19257;lo_module_0_stmt_19035;lo_module_0_stmt_19259;lo_module_0_stmt_19260;lo_module_0_stmt_19261;lo_module_0_stmt_19105;lo_module_0_stmt_19263;lo_module_0_stmt_19264;lo_module_0_stmt_19265;lo_module_0_stmt_19041;lo_module_0_stmt_19267;lo_module_0_stmt_19268;lo_module_0_stmt_19269;lo_module_0_stmt_19270;lo_module_0_stmt_19271;lo_module_0_stmt_19272;lo_module_0_stmt_19285;lo_module_0_stmt_19290;lo_module_0_stmt_19273;lo_module_0_stmt_19274;lo_module_0_stmt_19286;lo_module_0_stmt_19291;lo_module_0_stmt_19121;lo_module_0_stmt_19122;lo_module_0_stmt_19287;lo_module_0_stmt_19292;lo_module_0_stmt_19275;lo_module_0_stmt_19288;lo_module_0_stmt_19293;lo_module_0_stmt_19276;lo_module_0_stmt_19277;lo_module_0_stmt_19289;lo_module_0_stmt_19294;lo_module_0_stmt_19295;lo_module_0_stmt_19067;lo_module_0_stmt_19333;lo_module_0_stmt_19334;lo_module_0_stmt_19335;lo_module_0_stmt_19336;lo_module_0_stmt_19337;lo_module_0_stmt_19309;lo_module_0_stmt_19310;lo_module_0_stmt_19311;lo_module_0_stmt_19301;lo_module_0_stmt_19307;lo_module_0_stmt_19308;lo_module_0_stmt_19312;lo_module_0_stmt_19313;lo_module_0_stmt_19314;lo_module_0_stmt_19315;lo_module_0_stmt_19329;lo_module_0_stmt_19330;lo_module_0_stmt_19331;lo_module_0_stmt_19332;lo_module_0_stmt_21643;lo_module_0_stmt_21644;lo_module_0_stmt_21645;lo_module_0_stmt_21646;lo_module_0_stmt_21672;lo_module_0_stmt_61395;lo_module_0_stmt_63935;lo_module_0_stmt_56516;lo_module_0_stmt_21969;lo_module_0_stmt_21968;lo_module_0_stmt_56473;lo_module_0_stmt_64559;lo_module_0_stmt_65050;lo_module_0_stmt_61560;lo_module_0_stmt_65071;lo_module_0_stmt_56336;lo_module_0_stmt_21841;lo_module_0_stmt_21403].
Definition positions : seq nat := [::19284;19070;19124;19125;19068;19127;19128;19129;19115;19131;19132;19133;19109;19135;19136;19137;19037;19139;19140;19141;19076;19143;19144;19145;19033;19147;19148;19149;19039;19151;19152;19153;19089;19155;19156;19157;19083;19159;19160;19161;19069;19163;19164;19165;19167;19168;19169;18940;19060;18939;19061;19062;18938;19063;19064;18937;19055;18936;19056;19057;18935;19058;19059;19065;18934;19049;18933;19050;19051;18932;19052;19053;18931;19044;18930;19045;19046;18929;19047;19048;19054;19066;19171;19172;19173;18997;19175;19176;19177;19081;19179;19180;19181;19079;19183;19184;19185;19020;19187;19188;19189;19119;19191;19192;19193;19043;19195;19196;19197;19075;19199;19200;19201;19073;19203;19204;19205;19018;19207;19208;19209;19113;19211;19212;19213;19099;19100;19097;19098;19101;19094;19095;19092;19093;19096;19102;19103;19215;19216;19217;19022;19219;19220;19221;19111;19223;19224;19225;19077;19227;19228;19229;19117;19231;19232;19233;19071;19235;19236;19237;19107;19239;19240;19241;19085;19243;19244;19245;19072;19247;19248;19249;19087;19251;19252;19253;19091;19255;19256;19257;19035;19259;19260;19261;19105;19263;19264;19265;19041;19267;19268;19269;19270;19271;19272;19285;19290;19273;19274;19286;19291;19121;19122;19287;19292;19275;19288;19293;19276;19277;19289;19294;19295;19067;19333;19334;19335;19336;19337;19309;19310;19311;19301;19307;19308;19312;19313;19314;19315;19329;19330;19331;19332;21643;21644;21645;21646;21672;61395;63935;56516;21969;21968;56473;64559;65050;61560;65071;56336;21841;21403].
Lemma selected_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun i=>i<size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter : all x0_pending_filter statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma selected_nth_member {A : Type} (default : A) xs indices :
 (forall i, List.In i indices -> (i < size xs)%nat) ->
 forall x, List.In x (map (nth default xs) indices) -> List.In x xs.
Proof.
 intros Bounds x Member. apply List.in_map_iff in Member as [i [Equal Member]].
 subst x. exact (nth_list_member _ _ _ _ (Bounds i Member)).
Qed.
Lemma member_pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Member' := Member. rewrite <- selected_slice in Member'.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + intros i In. exact (OX_N.all_list_member _ _ _ _ selected_bounds In).
   + exact Member'.
 - exact (OX_N.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Ltac member := apply member_pending; cbn [statements List.In]; tauto.
Lemma wire_type choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In (identifier,Fuint width) wires -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=> Member.
 have Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
 have Outside:=OX_N.all_list_member _ _ _ _ outside_pending Member.
 cbn [OX_T.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 have Frame:TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.find identifier (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply OX_X.x0_settle_type_frame; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
 have Converted:=type_find_congruence identifier _ _ Frame.
 by rewrite Converted Initial.
Qed.
Print Assumptions wire_type.
Lemma statement_by_index index : index < size statements -> List.In(nth (@Sskip VarOrder.T) statements index)(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intro Bound. apply member_pending. exact(nth_list_member firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) statements index Bound). Qed.
End DUTLSUSATPBindings.
