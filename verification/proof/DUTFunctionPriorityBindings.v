From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTFunctionPriorityBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(48462%num,Fuint 7);(48406%num,Fuint 7)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_10826;lo_module_0_stmt_10827;lo_module_0_stmt_10828;lo_module_0_stmt_10829;lo_module_0_stmt_10830;lo_module_0_stmt_10831;lo_module_0_stmt_10832;lo_module_0_stmt_10833;lo_module_0_stmt_10834;lo_module_0_stmt_10835;lo_module_0_stmt_10836;lo_module_0_stmt_10837;lo_module_0_stmt_10838;lo_module_0_stmt_10839;lo_module_0_stmt_10840;lo_module_0_stmt_10841;lo_module_0_stmt_10842;lo_module_0_stmt_10843;lo_module_0_stmt_10844;lo_module_0_stmt_10845;lo_module_0_stmt_10846;lo_module_0_stmt_10847;lo_module_0_stmt_10848;lo_module_0_stmt_10849;lo_module_0_stmt_10850;lo_module_0_stmt_10851;lo_module_0_stmt_10852;lo_module_0_stmt_10853;lo_module_0_stmt_10854;lo_module_0_stmt_10855;lo_module_0_stmt_10856;lo_module_0_stmt_10857;lo_module_0_stmt_10858;lo_module_0_stmt_10859;lo_module_0_stmt_10860;lo_module_0_stmt_10861;lo_module_0_stmt_10862;lo_module_0_stmt_10863;lo_module_0_stmt_10864;lo_module_0_stmt_10865;lo_module_0_stmt_10866;lo_module_0_stmt_10867;lo_module_0_stmt_10868;lo_module_0_stmt_10869;lo_module_0_stmt_10870;lo_module_0_stmt_10871;lo_module_0_stmt_10872;lo_module_0_stmt_10873;lo_module_0_stmt_10874;lo_module_0_stmt_10875;lo_module_0_stmt_10876;lo_module_0_stmt_10877;lo_module_0_stmt_10878;lo_module_0_stmt_10879;lo_module_0_stmt_10880;lo_module_0_stmt_10881;lo_module_0_stmt_10882;lo_module_0_stmt_10883;lo_module_0_stmt_10884;lo_module_0_stmt_10885;lo_module_0_stmt_10886;lo_module_0_stmt_10887;lo_module_0_stmt_10888;lo_module_0_stmt_10889;lo_module_0_stmt_10890;lo_module_0_stmt_10891;lo_module_0_stmt_10892;lo_module_0_stmt_10893;lo_module_0_stmt_10894;lo_module_0_stmt_10895;lo_module_0_stmt_10896;lo_module_0_stmt_10897;lo_module_0_stmt_10898;lo_module_0_stmt_10899;lo_module_0_stmt_10900;lo_module_0_stmt_10901;lo_module_0_stmt_10902;lo_module_0_stmt_10903;lo_module_0_stmt_10904;lo_module_0_stmt_10905;lo_module_0_stmt_10906;lo_module_0_stmt_10907;lo_module_0_stmt_10908;lo_module_0_stmt_10909;lo_module_0_stmt_10910;lo_module_0_stmt_10911;lo_module_0_stmt_10912;lo_module_0_stmt_10913;lo_module_0_stmt_10914;lo_module_0_stmt_10915;lo_module_0_stmt_10916;lo_module_0_stmt_10917;lo_module_0_stmt_10918;lo_module_0_stmt_10919;lo_module_0_stmt_10920;lo_module_0_stmt_10921;lo_module_0_stmt_10922;lo_module_0_stmt_10923;lo_module_0_stmt_10924;lo_module_0_stmt_10925;lo_module_0_stmt_10926;lo_module_0_stmt_10927;lo_module_0_stmt_10928;lo_module_0_stmt_10929;lo_module_0_stmt_10930;lo_module_0_stmt_10931;lo_module_0_stmt_10932;lo_module_0_stmt_10933;lo_module_0_stmt_10934;lo_module_0_stmt_10935;lo_module_0_stmt_10936;lo_module_0_stmt_10937;lo_module_0_stmt_10938;lo_module_0_stmt_10939;lo_module_0_stmt_10940;lo_module_0_stmt_10941;lo_module_0_stmt_10942;lo_module_0_stmt_10943;lo_module_0_stmt_10944;lo_module_0_stmt_10945;lo_module_0_stmt_10946;lo_module_0_stmt_10947;lo_module_0_stmt_10948;lo_module_0_stmt_10949;lo_module_0_stmt_10961;lo_module_0_stmt_11620;lo_module_0_stmt_11625;lo_module_0_stmt_11629;lo_module_0_stmt_11630;lo_module_0_stmt_11631;lo_module_0_stmt_12373;lo_module_0_stmt_12374;lo_module_0_stmt_12375;lo_module_0_stmt_12376;lo_module_0_stmt_12377;lo_module_0_stmt_12378;lo_module_0_stmt_12379;lo_module_0_stmt_12380;lo_module_0_stmt_12381;lo_module_0_stmt_12382;lo_module_0_stmt_12383;lo_module_0_stmt_12384;lo_module_0_stmt_12385;lo_module_0_stmt_12386;lo_module_0_stmt_12387;lo_module_0_stmt_12388;lo_module_0_stmt_12389;lo_module_0_stmt_12390;lo_module_0_stmt_12391;lo_module_0_stmt_12392;lo_module_0_stmt_12393;lo_module_0_stmt_12394;lo_module_0_stmt_12395;lo_module_0_stmt_12396;lo_module_0_stmt_12397;lo_module_0_stmt_12398;lo_module_0_stmt_12399;lo_module_0_stmt_12400;lo_module_0_stmt_12401;lo_module_0_stmt_12402;lo_module_0_stmt_12403;lo_module_0_stmt_12404;lo_module_0_stmt_12405;lo_module_0_stmt_12406;lo_module_0_stmt_12407;lo_module_0_stmt_12408;lo_module_0_stmt_12409;lo_module_0_stmt_12410;lo_module_0_stmt_12411;lo_module_0_stmt_12412;lo_module_0_stmt_12413;lo_module_0_stmt_12414;lo_module_0_stmt_12415;lo_module_0_stmt_12416;lo_module_0_stmt_12417;lo_module_0_stmt_12418;lo_module_0_stmt_12419;lo_module_0_stmt_12420;lo_module_0_stmt_12421;lo_module_0_stmt_12422;lo_module_0_stmt_12423;lo_module_0_stmt_12424;lo_module_0_stmt_12425;lo_module_0_stmt_12426;lo_module_0_stmt_12427;lo_module_0_stmt_12428;lo_module_0_stmt_12429;lo_module_0_stmt_12430;lo_module_0_stmt_12431;lo_module_0_stmt_12432;lo_module_0_stmt_12433;lo_module_0_stmt_12434;lo_module_0_stmt_12435;lo_module_0_stmt_12436;lo_module_0_stmt_12437;lo_module_0_stmt_12438;lo_module_0_stmt_12439;lo_module_0_stmt_12440;lo_module_0_stmt_12441;lo_module_0_stmt_12442;lo_module_0_stmt_12443;lo_module_0_stmt_12444;lo_module_0_stmt_12445;lo_module_0_stmt_12446;lo_module_0_stmt_12447;lo_module_0_stmt_12448;lo_module_0_stmt_12449;lo_module_0_stmt_12450;lo_module_0_stmt_12451;lo_module_0_stmt_12452;lo_module_0_stmt_12453;lo_module_0_stmt_12454;lo_module_0_stmt_12455;lo_module_0_stmt_12456;lo_module_0_stmt_12457;lo_module_0_stmt_12458;lo_module_0_stmt_12459;lo_module_0_stmt_12460;lo_module_0_stmt_12461;lo_module_0_stmt_12462;lo_module_0_stmt_12463;lo_module_0_stmt_12464;lo_module_0_stmt_12465;lo_module_0_stmt_12466;lo_module_0_stmt_12467;lo_module_0_stmt_12468;lo_module_0_stmt_12469;lo_module_0_stmt_12470;lo_module_0_stmt_12471;lo_module_0_stmt_12472;lo_module_0_stmt_12473;lo_module_0_stmt_12474;lo_module_0_stmt_12475;lo_module_0_stmt_12476;lo_module_0_stmt_12477;lo_module_0_stmt_12478;lo_module_0_stmt_12479;lo_module_0_stmt_12480;lo_module_0_stmt_12481;lo_module_0_stmt_12482;lo_module_0_stmt_12483;lo_module_0_stmt_12484;lo_module_0_stmt_12485;lo_module_0_stmt_12486;lo_module_0_stmt_12487;lo_module_0_stmt_12488;lo_module_0_stmt_12489;lo_module_0_stmt_12490;lo_module_0_stmt_12491;lo_module_0_stmt_12492;lo_module_0_stmt_12493;lo_module_0_stmt_12494;lo_module_0_stmt_12495;lo_module_0_stmt_12496;lo_module_0_stmt_12508;lo_module_0_stmt_13167;lo_module_0_stmt_13172;lo_module_0_stmt_13176;lo_module_0_stmt_13177;lo_module_0_stmt_13178;lo_module_0_stmt_11757;lo_module_0_stmt_13304].
Definition positions : seq nat := [::10826;10827;10828;10829;10830;10831;10832;10833;10834;10835;10836;10837;10838;10839;10840;10841;10842;10843;10844;10845;10846;10847;10848;10849;10850;10851;10852;10853;10854;10855;10856;10857;10858;10859;10860;10861;10862;10863;10864;10865;10866;10867;10868;10869;10870;10871;10872;10873;10874;10875;10876;10877;10878;10879;10880;10881;10882;10883;10884;10885;10886;10887;10888;10889;10890;10891;10892;10893;10894;10895;10896;10897;10898;10899;10900;10901;10902;10903;10904;10905;10906;10907;10908;10909;10910;10911;10912;10913;10914;10915;10916;10917;10918;10919;10920;10921;10922;10923;10924;10925;10926;10927;10928;10929;10930;10931;10932;10933;10934;10935;10936;10937;10938;10939;10940;10941;10942;10943;10944;10945;10946;10947;10948;10949;10961;11620;11625;11629;11630;11631;12373;12374;12375;12376;12377;12378;12379;12380;12381;12382;12383;12384;12385;12386;12387;12388;12389;12390;12391;12392;12393;12394;12395;12396;12397;12398;12399;12400;12401;12402;12403;12404;12405;12406;12407;12408;12409;12410;12411;12412;12413;12414;12415;12416;12417;12418;12419;12420;12421;12422;12423;12424;12425;12426;12427;12428;12429;12430;12431;12432;12433;12434;12435;12436;12437;12438;12439;12440;12441;12442;12443;12444;12445;12446;12447;12448;12449;12450;12451;12452;12453;12454;12455;12456;12457;12458;12459;12460;12461;12462;12463;12464;12465;12466;12467;12468;12469;12470;12471;12472;12473;12474;12475;12476;12477;12478;12479;12480;12481;12482;12483;12484;12485;12486;12487;12488;12489;12490;12491;12492;12493;12494;12495;12496;12508;13167;13172;13176;13177;13178;11757;13304].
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
End DUTFunctionPriorityBindings.
