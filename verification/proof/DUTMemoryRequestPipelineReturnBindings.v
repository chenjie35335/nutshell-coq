From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTMemoryRequestPipelineReturnBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(4298%num,Fuint 3);(3604%num,Fuint 1);(3622%num,Fuint 1);(3600%num,Fuint 1);(3599%num,Fuint 1);(3598%num,Fuint 1);(3644%num,Fuint 1);(3607%num,Fuint 1);(4286%num,Fuint 1);(3643%num,Fuint 1);(3642%num,Fuint 1);(3608%num,Fuint 1);(3650%num,Fuint 1);(3616%num,Fuint 1);(3700%num,Fuint 1);(4288%num,Fuint 1)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_59704;lo_module_0_stmt_59929;lo_module_0_stmt_59621;lo_module_0_stmt_59622;lo_module_0_stmt_59690;lo_module_0_stmt_59692;lo_module_0_stmt_59693;lo_module_0_stmt_59691;lo_module_0_stmt_59694;lo_module_0_stmt_59695;lo_module_0_stmt_59696;lo_module_0_stmt_59697;lo_module_0_stmt_59698;lo_module_0_stmt_59699;lo_module_0_stmt_59700;lo_module_0_stmt_59701;lo_module_0_stmt_59702;lo_module_0_stmt_59705;lo_module_0_stmt_59688;lo_module_0_stmt_59706;lo_module_0_stmt_59707;lo_module_0_stmt_59708;lo_module_0_stmt_59709;lo_module_0_stmt_59710;lo_module_0_stmt_59711;lo_module_0_stmt_59712;lo_module_0_stmt_59713;lo_module_0_stmt_59714;lo_module_0_stmt_59715;lo_module_0_stmt_59716;lo_module_0_stmt_59717;lo_module_0_stmt_59685;lo_module_0_stmt_59718;lo_module_0_stmt_59687;lo_module_0_stmt_59719;lo_module_0_stmt_59720;lo_module_0_stmt_59721;lo_module_0_stmt_59722;lo_module_0_stmt_59723;lo_module_0_stmt_59724;lo_module_0_stmt_59725;lo_module_0_stmt_59726;lo_module_0_stmt_59727;lo_module_0_stmt_59728;lo_module_0_stmt_59729;lo_module_0_stmt_59730;lo_module_0_stmt_59731;lo_module_0_stmt_59732;lo_module_0_stmt_59733;lo_module_0_stmt_59734;lo_module_0_stmt_59735;lo_module_0_stmt_59736;lo_module_0_stmt_59738;lo_module_0_stmt_59764;lo_module_0_stmt_59765;lo_module_0_stmt_59766;lo_module_0_stmt_59767;lo_module_0_stmt_59768;lo_module_0_stmt_59769;lo_module_0_stmt_59771;lo_module_0_stmt_59772;lo_module_0_stmt_59773;lo_module_0_stmt_59774;lo_module_0_stmt_59775;lo_module_0_stmt_59776;lo_module_0_stmt_59777;lo_module_0_stmt_59778;lo_module_0_stmt_59779;lo_module_0_stmt_59780;lo_module_0_stmt_59781;lo_module_0_stmt_59782;lo_module_0_stmt_59783;lo_module_0_stmt_59784;lo_module_0_stmt_59785;lo_module_0_stmt_59786;lo_module_0_stmt_59787;lo_module_0_stmt_59788;lo_module_0_stmt_59789;lo_module_0_stmt_59790;lo_module_0_stmt_59791;lo_module_0_stmt_59792;lo_module_0_stmt_59793;lo_module_0_stmt_59794;lo_module_0_stmt_59795;lo_module_0_stmt_59796;lo_module_0_stmt_59797;lo_module_0_stmt_59798;lo_module_0_stmt_59799;lo_module_0_stmt_59800;lo_module_0_stmt_59801;lo_module_0_stmt_59802;lo_module_0_stmt_59803;lo_module_0_stmt_59804;lo_module_0_stmt_59805;lo_module_0_stmt_59806;lo_module_0_stmt_59807;lo_module_0_stmt_59808;lo_module_0_stmt_59809;lo_module_0_stmt_59810;lo_module_0_stmt_59811;lo_module_0_stmt_59812;lo_module_0_stmt_59813;lo_module_0_stmt_59814;lo_module_0_stmt_59815;lo_module_0_stmt_59816;lo_module_0_stmt_59817;lo_module_0_stmt_59818;lo_module_0_stmt_59819;lo_module_0_stmt_59820;lo_module_0_stmt_59821;lo_module_0_stmt_59822;lo_module_0_stmt_59823;lo_module_0_stmt_59824;lo_module_0_stmt_59825;lo_module_0_stmt_59826;lo_module_0_stmt_59827;lo_module_0_stmt_59828;lo_module_0_stmt_59829;lo_module_0_stmt_59830;lo_module_0_stmt_59831;lo_module_0_stmt_59832;lo_module_0_stmt_59833;lo_module_0_stmt_59834;lo_module_0_stmt_59835;lo_module_0_stmt_59836;lo_module_0_stmt_59686;lo_module_0_stmt_59837;lo_module_0_stmt_59838;lo_module_0_stmt_59839;lo_module_0_stmt_59840;lo_module_0_stmt_59841;lo_module_0_stmt_59842;lo_module_0_stmt_59843;lo_module_0_stmt_59844;lo_module_0_stmt_59845;lo_module_0_stmt_59846;lo_module_0_stmt_59847;lo_module_0_stmt_59848;lo_module_0_stmt_59849;lo_module_0_stmt_59850;lo_module_0_stmt_59851;lo_module_0_stmt_59852;lo_module_0_stmt_59853;lo_module_0_stmt_59854;lo_module_0_stmt_59855;lo_module_0_stmt_59856;lo_module_0_stmt_59857;lo_module_0_stmt_59858;lo_module_0_stmt_59859;lo_module_0_stmt_59860;lo_module_0_stmt_59861;lo_module_0_stmt_59862;lo_module_0_stmt_59863;lo_module_0_stmt_59864;lo_module_0_stmt_59865;lo_module_0_stmt_59866;lo_module_0_stmt_59867;lo_module_0_stmt_59868;lo_module_0_stmt_59869;lo_module_0_stmt_59870;lo_module_0_stmt_59871;lo_module_0_stmt_59930;lo_module_0_stmt_59623;lo_module_0_stmt_59624;lo_module_0_stmt_59625;lo_module_0_stmt_59931;lo_module_0_stmt_59932;lo_module_0_stmt_59936;lo_module_0_stmt_59941;lo_module_0_stmt_59946;lo_module_0_stmt_59947;lo_module_0_stmt_59948;lo_module_0_stmt_59990;lo_module_0_stmt_59951;lo_module_0_stmt_59993;lo_module_0_stmt_59994;lo_module_0_stmt_59952;lo_module_0_stmt_59995;lo_module_0_stmt_59996;lo_module_0_stmt_59997;lo_module_0_stmt_59998;lo_module_0_stmt_59999;lo_module_0_stmt_60017;lo_module_0_stmt_60018;lo_module_0_stmt_60026;lo_module_0_stmt_60037;lo_module_0_stmt_60043;lo_module_0_stmt_60059;lo_module_0_stmt_60067;lo_module_0_stmt_60068;lo_module_0_stmt_60069;lo_module_0_stmt_60070;lo_module_0_stmt_60071;lo_module_0_stmt_60072;lo_module_0_stmt_60073;lo_module_0_stmt_60074;lo_module_0_stmt_60075;lo_module_0_stmt_60078;lo_module_0_stmt_60079;lo_module_0_stmt_60080;lo_module_0_stmt_60083;lo_module_0_stmt_60091;lo_module_0_stmt_60101;lo_module_0_stmt_60115;lo_module_0_stmt_61559;lo_module_0_stmt_61543;lo_module_0_stmt_61562;lo_module_0_stmt_61563;lo_module_0_stmt_61564;lo_module_0_stmt_60736;lo_module_0_stmt_61556;lo_module_0_stmt_60737;lo_module_0_stmt_60738;lo_module_0_stmt_61555;lo_module_0_stmt_60730;lo_module_0_stmt_61549;lo_module_0_stmt_60720].
Definition positions : seq nat := [::59704;59929;59621;59622;59690;59692;59693;59691;59694;59695;59696;59697;59698;59699;59700;59701;59702;59705;59688;59706;59707;59708;59709;59710;59711;59712;59713;59714;59715;59716;59717;59685;59718;59687;59719;59720;59721;59722;59723;59724;59725;59726;59727;59728;59729;59730;59731;59732;59733;59734;59735;59736;59738;59764;59765;59766;59767;59768;59769;59771;59772;59773;59774;59775;59776;59777;59778;59779;59780;59781;59782;59783;59784;59785;59786;59787;59788;59789;59790;59791;59792;59793;59794;59795;59796;59797;59798;59799;59800;59801;59802;59803;59804;59805;59806;59807;59808;59809;59810;59811;59812;59813;59814;59815;59816;59817;59818;59819;59820;59821;59822;59823;59824;59825;59826;59827;59828;59829;59830;59831;59832;59833;59834;59835;59836;59686;59837;59838;59839;59840;59841;59842;59843;59844;59845;59846;59847;59848;59849;59850;59851;59852;59853;59854;59855;59856;59857;59858;59859;59860;59861;59862;59863;59864;59865;59866;59867;59868;59869;59870;59871;59930;59623;59624;59625;59931;59932;59936;59941;59946;59947;59948;59990;59951;59993;59994;59952;59995;59996;59997;59998;59999;60017;60018;60026;60037;60043;60059;60067;60068;60069;60070;60071;60072;60073;60074;60075;60078;60079;60080;60083;60091;60101;60115;61559;61543;61562;61563;61564;60736;61556;60737;60738;61555;60730;61549;60720].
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
End DUTMemoryRequestPipelineReturnBindings.
