From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module AddressBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(8786%num,Fuint 1);(8789%num,Fuint 1);(8792%num,Fuint 1)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_54360;lo_module_0_stmt_54003;lo_module_0_stmt_51795;lo_module_0_stmt_51664;lo_module_0_stmt_32441;lo_module_0_stmt_42493;lo_module_0_stmt_42441;lo_module_0_stmt_42095;lo_module_0_stmt_42037;lo_module_0_stmt_41712;lo_module_0_stmt_41693;lo_module_0_stmt_41381;lo_module_0_stmt_41323;lo_module_0_stmt_39346;lo_module_0_stmt_39294;lo_module_0_stmt_38914;lo_module_0_stmt_38854;lo_module_0_stmt_38432;lo_module_0_stmt_38413;lo_module_0_stmt_38101;lo_module_0_stmt_38041;lo_module_0_stmt_37750;lo_module_0_stmt_37730;lo_module_0_stmt_37711;lo_module_0_stmt_37399;lo_module_0_stmt_37348;lo_module_0_stmt_37291;lo_module_0_stmt_36971;lo_module_0_stmt_36920;lo_module_0_stmt_36864;lo_module_0_stmt_35394;lo_module_0_stmt_35374;lo_module_0_stmt_35355;lo_module_0_stmt_35074;lo_module_0_stmt_35054;lo_module_0_stmt_35035;lo_module_0_stmt_34753;lo_module_0_stmt_34733;lo_module_0_stmt_34419;lo_module_0_stmt_34368;lo_module_0_stmt_34312;lo_module_0_stmt_33993;lo_module_0_stmt_33937;lo_module_0_stmt_33616;lo_module_0_stmt_33565;lo_module_0_stmt_33506;lo_module_0_stmt_33186;lo_module_0_stmt_33135;lo_module_0_stmt_33076;lo_module_0_stmt_32756;lo_module_0_stmt_32704;lo_module_0_stmt_32643;lo_module_0_stmt_54357;lo_module_0_stmt_54000;lo_module_0_stmt_51792;lo_module_0_stmt_51661;lo_module_0_stmt_32429;lo_module_0_stmt_42490;lo_module_0_stmt_42438;lo_module_0_stmt_42092;lo_module_0_stmt_42034;lo_module_0_stmt_41709;lo_module_0_stmt_41690;lo_module_0_stmt_41378;lo_module_0_stmt_41320;lo_module_0_stmt_39343;lo_module_0_stmt_39291;lo_module_0_stmt_38911;lo_module_0_stmt_38851;lo_module_0_stmt_38429;lo_module_0_stmt_38410;lo_module_0_stmt_38098;lo_module_0_stmt_38038;lo_module_0_stmt_37747;lo_module_0_stmt_37727;lo_module_0_stmt_37708;lo_module_0_stmt_37396;lo_module_0_stmt_37345;lo_module_0_stmt_37288;lo_module_0_stmt_36968;lo_module_0_stmt_36917;lo_module_0_stmt_36861;lo_module_0_stmt_35391;lo_module_0_stmt_35371;lo_module_0_stmt_35352;lo_module_0_stmt_35071;lo_module_0_stmt_35051;lo_module_0_stmt_35032;lo_module_0_stmt_34750;lo_module_0_stmt_34730;lo_module_0_stmt_34416;lo_module_0_stmt_34365;lo_module_0_stmt_34309;lo_module_0_stmt_33990;lo_module_0_stmt_33934;lo_module_0_stmt_33613;lo_module_0_stmt_33562;lo_module_0_stmt_33503;lo_module_0_stmt_33183;lo_module_0_stmt_33132;lo_module_0_stmt_33073;lo_module_0_stmt_32753;lo_module_0_stmt_32701;lo_module_0_stmt_32640;lo_module_0_stmt_54354;lo_module_0_stmt_53997;lo_module_0_stmt_51789;lo_module_0_stmt_51658;lo_module_0_stmt_32411;lo_module_0_stmt_42487;lo_module_0_stmt_42435;lo_module_0_stmt_42089;lo_module_0_stmt_42031;lo_module_0_stmt_41706;lo_module_0_stmt_41687;lo_module_0_stmt_41375;lo_module_0_stmt_41317;lo_module_0_stmt_39340;lo_module_0_stmt_39288;lo_module_0_stmt_38908;lo_module_0_stmt_38848;lo_module_0_stmt_38426;lo_module_0_stmt_38407;lo_module_0_stmt_38095;lo_module_0_stmt_38035;lo_module_0_stmt_37744;lo_module_0_stmt_37724;lo_module_0_stmt_37705;lo_module_0_stmt_37393;lo_module_0_stmt_37342;lo_module_0_stmt_37285;lo_module_0_stmt_36965;lo_module_0_stmt_36914;lo_module_0_stmt_36858;lo_module_0_stmt_35388;lo_module_0_stmt_35368;lo_module_0_stmt_35349;lo_module_0_stmt_35068;lo_module_0_stmt_35048;lo_module_0_stmt_35029;lo_module_0_stmt_34747;lo_module_0_stmt_34727;lo_module_0_stmt_34413;lo_module_0_stmt_34362;lo_module_0_stmt_34306;lo_module_0_stmt_33987;lo_module_0_stmt_33931;lo_module_0_stmt_33610;lo_module_0_stmt_33559;lo_module_0_stmt_33500;lo_module_0_stmt_33180;lo_module_0_stmt_33129;lo_module_0_stmt_33070;lo_module_0_stmt_32750;lo_module_0_stmt_32698;lo_module_0_stmt_32637;lo_module_0_stmt_26823;lo_module_0_stmt_26814;lo_module_0_stmt_26813;lo_module_0_stmt_26812;lo_module_0_stmt_26811;lo_module_0_stmt_22964;lo_module_0_stmt_22955;lo_module_0_stmt_22954;lo_module_0_stmt_22953;lo_module_0_stmt_22952;lo_module_0_stmt_27027;lo_module_0_stmt_27018;lo_module_0_stmt_27017;lo_module_0_stmt_27016;lo_module_0_stmt_27015;lo_module_0_stmt_23176;lo_module_0_stmt_23167;lo_module_0_stmt_23166;lo_module_0_stmt_23165;lo_module_0_stmt_23164;lo_module_0_stmt_27231;lo_module_0_stmt_27222;lo_module_0_stmt_27221;lo_module_0_stmt_27220;lo_module_0_stmt_27219;lo_module_0_stmt_23382;lo_module_0_stmt_23373;lo_module_0_stmt_23372;lo_module_0_stmt_23371;lo_module_0_stmt_23370;lo_module_0_stmt_27435;lo_module_0_stmt_27426;lo_module_0_stmt_27425;lo_module_0_stmt_27424;lo_module_0_stmt_27423;lo_module_0_stmt_23591;lo_module_0_stmt_23582;lo_module_0_stmt_23581;lo_module_0_stmt_23580;lo_module_0_stmt_23579;lo_module_0_stmt_22791].
Definition positions : seq nat := [::54360;54003;51795;51664;32441;42493;42441;42095;42037;41712;41693;41381;41323;39346;39294;38914;38854;38432;38413;38101;38041;37750;37730;37711;37399;37348;37291;36971;36920;36864;35394;35374;35355;35074;35054;35035;34753;34733;34419;34368;34312;33993;33937;33616;33565;33506;33186;33135;33076;32756;32704;32643;54357;54000;51792;51661;32429;42490;42438;42092;42034;41709;41690;41378;41320;39343;39291;38911;38851;38429;38410;38098;38038;37747;37727;37708;37396;37345;37288;36968;36917;36861;35391;35371;35352;35071;35051;35032;34750;34730;34416;34365;34309;33990;33934;33613;33562;33503;33183;33132;33073;32753;32701;32640;54354;53997;51789;51658;32411;42487;42435;42089;42031;41706;41687;41375;41317;39340;39288;38908;38848;38426;38407;38095;38035;37744;37724;37705;37393;37342;37285;36965;36914;36858;35388;35368;35349;35068;35048;35029;34747;34727;34413;34362;34306;33987;33931;33610;33559;33500;33180;33129;33070;32750;32698;32637;26823;26814;26813;26812;26811;22964;22955;22954;22953;22952;27027;27018;27017;27016;27015;23176;23167;23166;23165;23164;27231;27222;27221;27220;27219;23382;23373;23372;23371;23370;27435;27426;27425;27424;27423;23591;23582;23581;23580;23579;22791].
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
Proof. intros Bound. apply member_pending. exact(nth_list_member firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) statements index Bound). Qed.
Lemma canonical_wire choices_identifier : List.In(choices_identifier,Fuint 1) wires -> TE.vtyp choices_identifier OX_T.canonical_types=Fuint 1.
Proof.
 intros Member.
 have /eqP Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
 have Outside:=OX_N.all_list_member _ _ _ _ outside_full Member.
 cbn [OX_T.wire_initial_check] in Initial.
 unfold OX_T.canonical_types. rewrite (OX_T.complete_types_frame _ _ Outside). exact Initial.
Qed.
Definition nodes : seq VarOrder.T := [::8785%num;8788%num;8791%num].
Lemma abstract_types : all(fun id=>OX_T.abstract_node_types id lo_module_0_stmts None == Some(Fuint 1)) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_node identifier : List.In identifier nodes -> TE.vtyp identifier OX_T.canonical_types=Fuint 1.
Proof.
 intros Member. have /eqP Abstract:=OX_N.all_list_member _ _ _ _ abstract_types Member.
 unfold OX_T.canonical_types. have Positive:=OX_T.x0_stmts_nonempty.
 destruct(size lo_module_0_stmts) as [|n] eqn:Count;first discriminate.
 rewrite OX_T.complete_types_last.
 have Fact:=OX_T.abstract_node_types_sound identifier lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (OX_C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite Abstract in Fact. exact Fact.
Qed.
Print Assumptions canonical_wire.
Print Assumptions canonical_node.
End AddressBindings.
