From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTFUPriorityBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(48463%num,Fuint 3);(48407%num,Fuint 3)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_10702;lo_module_0_stmt_10703;lo_module_0_stmt_10704;lo_module_0_stmt_10705;lo_module_0_stmt_10706;lo_module_0_stmt_10707;lo_module_0_stmt_10708;lo_module_0_stmt_10709;lo_module_0_stmt_10710;lo_module_0_stmt_10711;lo_module_0_stmt_10712;lo_module_0_stmt_10713;lo_module_0_stmt_10714;lo_module_0_stmt_10715;lo_module_0_stmt_10716;lo_module_0_stmt_10717;lo_module_0_stmt_10718;lo_module_0_stmt_10719;lo_module_0_stmt_10720;lo_module_0_stmt_10721;lo_module_0_stmt_10722;lo_module_0_stmt_10723;lo_module_0_stmt_10724;lo_module_0_stmt_10725;lo_module_0_stmt_10726;lo_module_0_stmt_10727;lo_module_0_stmt_10728;lo_module_0_stmt_10729;lo_module_0_stmt_10730;lo_module_0_stmt_10731;lo_module_0_stmt_10732;lo_module_0_stmt_10733;lo_module_0_stmt_10734;lo_module_0_stmt_10735;lo_module_0_stmt_10736;lo_module_0_stmt_10737;lo_module_0_stmt_10738;lo_module_0_stmt_10739;lo_module_0_stmt_10740;lo_module_0_stmt_10741;lo_module_0_stmt_10742;lo_module_0_stmt_10743;lo_module_0_stmt_10744;lo_module_0_stmt_10745;lo_module_0_stmt_10746;lo_module_0_stmt_10747;lo_module_0_stmt_10748;lo_module_0_stmt_10749;lo_module_0_stmt_10750;lo_module_0_stmt_10751;lo_module_0_stmt_10752;lo_module_0_stmt_10753;lo_module_0_stmt_10754;lo_module_0_stmt_10755;lo_module_0_stmt_10756;lo_module_0_stmt_10757;lo_module_0_stmt_10758;lo_module_0_stmt_10759;lo_module_0_stmt_10760;lo_module_0_stmt_10761;lo_module_0_stmt_10762;lo_module_0_stmt_10763;lo_module_0_stmt_10764;lo_module_0_stmt_10765;lo_module_0_stmt_10766;lo_module_0_stmt_10767;lo_module_0_stmt_10768;lo_module_0_stmt_10769;lo_module_0_stmt_10770;lo_module_0_stmt_10771;lo_module_0_stmt_10772;lo_module_0_stmt_10773;lo_module_0_stmt_10774;lo_module_0_stmt_10775;lo_module_0_stmt_10776;lo_module_0_stmt_10777;lo_module_0_stmt_10778;lo_module_0_stmt_10779;lo_module_0_stmt_10780;lo_module_0_stmt_10781;lo_module_0_stmt_10782;lo_module_0_stmt_10783;lo_module_0_stmt_10784;lo_module_0_stmt_10785;lo_module_0_stmt_10786;lo_module_0_stmt_10787;lo_module_0_stmt_10788;lo_module_0_stmt_10789;lo_module_0_stmt_10790;lo_module_0_stmt_10791;lo_module_0_stmt_10792;lo_module_0_stmt_10793;lo_module_0_stmt_10794;lo_module_0_stmt_10795;lo_module_0_stmt_10796;lo_module_0_stmt_10797;lo_module_0_stmt_10798;lo_module_0_stmt_10799;lo_module_0_stmt_10800;lo_module_0_stmt_10801;lo_module_0_stmt_10802;lo_module_0_stmt_10803;lo_module_0_stmt_10804;lo_module_0_stmt_10805;lo_module_0_stmt_10806;lo_module_0_stmt_10807;lo_module_0_stmt_10808;lo_module_0_stmt_10809;lo_module_0_stmt_10810;lo_module_0_stmt_10811;lo_module_0_stmt_10812;lo_module_0_stmt_10813;lo_module_0_stmt_10814;lo_module_0_stmt_10815;lo_module_0_stmt_10816;lo_module_0_stmt_10817;lo_module_0_stmt_10818;lo_module_0_stmt_10819;lo_module_0_stmt_10820;lo_module_0_stmt_10821;lo_module_0_stmt_10822;lo_module_0_stmt_10823;lo_module_0_stmt_10824;lo_module_0_stmt_10825;lo_module_0_stmt_10958;lo_module_0_stmt_12249;lo_module_0_stmt_12250;lo_module_0_stmt_12251;lo_module_0_stmt_12252;lo_module_0_stmt_12253;lo_module_0_stmt_12254;lo_module_0_stmt_12255;lo_module_0_stmt_12256;lo_module_0_stmt_12257;lo_module_0_stmt_12258;lo_module_0_stmt_12259;lo_module_0_stmt_12260;lo_module_0_stmt_12261;lo_module_0_stmt_12262;lo_module_0_stmt_12263;lo_module_0_stmt_12264;lo_module_0_stmt_12265;lo_module_0_stmt_12266;lo_module_0_stmt_12267;lo_module_0_stmt_12268;lo_module_0_stmt_12269;lo_module_0_stmt_12270;lo_module_0_stmt_12271;lo_module_0_stmt_12272;lo_module_0_stmt_12273;lo_module_0_stmt_12274;lo_module_0_stmt_12275;lo_module_0_stmt_12276;lo_module_0_stmt_12277;lo_module_0_stmt_12278;lo_module_0_stmt_12279;lo_module_0_stmt_12280;lo_module_0_stmt_12281;lo_module_0_stmt_12282;lo_module_0_stmt_12283;lo_module_0_stmt_12284;lo_module_0_stmt_12285;lo_module_0_stmt_12286;lo_module_0_stmt_12287;lo_module_0_stmt_12288;lo_module_0_stmt_12289;lo_module_0_stmt_12290;lo_module_0_stmt_12291;lo_module_0_stmt_12292;lo_module_0_stmt_12293;lo_module_0_stmt_12294;lo_module_0_stmt_12295;lo_module_0_stmt_12296;lo_module_0_stmt_12297;lo_module_0_stmt_12298;lo_module_0_stmt_12299;lo_module_0_stmt_12300;lo_module_0_stmt_12301;lo_module_0_stmt_12302;lo_module_0_stmt_12303;lo_module_0_stmt_12304;lo_module_0_stmt_12305;lo_module_0_stmt_12306;lo_module_0_stmt_12307;lo_module_0_stmt_12308;lo_module_0_stmt_12309;lo_module_0_stmt_12310;lo_module_0_stmt_12311;lo_module_0_stmt_12312;lo_module_0_stmt_12313;lo_module_0_stmt_12314;lo_module_0_stmt_12315;lo_module_0_stmt_12316;lo_module_0_stmt_12317;lo_module_0_stmt_12318;lo_module_0_stmt_12319;lo_module_0_stmt_12320;lo_module_0_stmt_12321;lo_module_0_stmt_12322;lo_module_0_stmt_12323;lo_module_0_stmt_12324;lo_module_0_stmt_12325;lo_module_0_stmt_12326;lo_module_0_stmt_12327;lo_module_0_stmt_12328;lo_module_0_stmt_12329;lo_module_0_stmt_12330;lo_module_0_stmt_12331;lo_module_0_stmt_12332;lo_module_0_stmt_12333;lo_module_0_stmt_12334;lo_module_0_stmt_12335;lo_module_0_stmt_12336;lo_module_0_stmt_12337;lo_module_0_stmt_12338;lo_module_0_stmt_12339;lo_module_0_stmt_12340;lo_module_0_stmt_12341;lo_module_0_stmt_12342;lo_module_0_stmt_12343;lo_module_0_stmt_12344;lo_module_0_stmt_12345;lo_module_0_stmt_12346;lo_module_0_stmt_12347;lo_module_0_stmt_12348;lo_module_0_stmt_12349;lo_module_0_stmt_12350;lo_module_0_stmt_12351;lo_module_0_stmt_12352;lo_module_0_stmt_12353;lo_module_0_stmt_12354;lo_module_0_stmt_12355;lo_module_0_stmt_12356;lo_module_0_stmt_12357;lo_module_0_stmt_12358;lo_module_0_stmt_12359;lo_module_0_stmt_12360;lo_module_0_stmt_12361;lo_module_0_stmt_12362;lo_module_0_stmt_12363;lo_module_0_stmt_12364;lo_module_0_stmt_12365;lo_module_0_stmt_12366;lo_module_0_stmt_12367;lo_module_0_stmt_12368;lo_module_0_stmt_12369;lo_module_0_stmt_12370;lo_module_0_stmt_12371;lo_module_0_stmt_12372;lo_module_0_stmt_12505;lo_module_0_stmt_11756;lo_module_0_stmt_13303].
Definition positions : seq nat := [::10702;10703;10704;10705;10706;10707;10708;10709;10710;10711;10712;10713;10714;10715;10716;10717;10718;10719;10720;10721;10722;10723;10724;10725;10726;10727;10728;10729;10730;10731;10732;10733;10734;10735;10736;10737;10738;10739;10740;10741;10742;10743;10744;10745;10746;10747;10748;10749;10750;10751;10752;10753;10754;10755;10756;10757;10758;10759;10760;10761;10762;10763;10764;10765;10766;10767;10768;10769;10770;10771;10772;10773;10774;10775;10776;10777;10778;10779;10780;10781;10782;10783;10784;10785;10786;10787;10788;10789;10790;10791;10792;10793;10794;10795;10796;10797;10798;10799;10800;10801;10802;10803;10804;10805;10806;10807;10808;10809;10810;10811;10812;10813;10814;10815;10816;10817;10818;10819;10820;10821;10822;10823;10824;10825;10958;12249;12250;12251;12252;12253;12254;12255;12256;12257;12258;12259;12260;12261;12262;12263;12264;12265;12266;12267;12268;12269;12270;12271;12272;12273;12274;12275;12276;12277;12278;12279;12280;12281;12282;12283;12284;12285;12286;12287;12288;12289;12290;12291;12292;12293;12294;12295;12296;12297;12298;12299;12300;12301;12302;12303;12304;12305;12306;12307;12308;12309;12310;12311;12312;12313;12314;12315;12316;12317;12318;12319;12320;12321;12322;12323;12324;12325;12326;12327;12328;12329;12330;12331;12332;12333;12334;12335;12336;12337;12338;12339;12340;12341;12342;12343;12344;12345;12346;12347;12348;12349;12350;12351;12352;12353;12354;12355;12356;12357;12358;12359;12360;12361;12362;12363;12364;12365;12366;12367;12368;12369;12370;12371;12372;12505;11756;13303].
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
Lemma node_by_index {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index sink body :
 index < size statements -> nth (@Sskip VarOrder.T) statements index=@Snode VarOrder.T sink body ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body.
Proof.
 intros Bound At. apply NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply member_pending. rewrite -At.
 exact(nth_list_member firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) statements index Bound).
Qed.
End DUTFUPriorityBindings.
