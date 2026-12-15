From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTMemoryRequestPipelineHitBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(3622%num,Fuint 1);(3603%num,Fuint 64);(3621%num,Fuint 39);(3611%num,Fuint 121);(3612%num,Fuint 121);(3613%num,Fuint 121);(3614%num,Fuint 121)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_59562;lo_module_0_stmt_59565;lo_module_0_stmt_59569;lo_module_0_stmt_59570;lo_module_0_stmt_59571;lo_module_0_stmt_59588;lo_module_0_stmt_59579;lo_module_0_stmt_59584;lo_module_0_stmt_59586;lo_module_0_stmt_59397;lo_module_0_stmt_59400;lo_module_0_stmt_59427;lo_module_0_stmt_59587;lo_module_0_stmt_59589;lo_module_0_stmt_59590;lo_module_0_stmt_59594;lo_module_0_stmt_59606;lo_module_0_stmt_59607;lo_module_0_stmt_59597;lo_module_0_stmt_59603;lo_module_0_stmt_59608;lo_module_0_stmt_59609;lo_module_0_stmt_59610;lo_module_0_stmt_59389;lo_module_0_stmt_59391;lo_module_0_stmt_59392;lo_module_0_stmt_59393;lo_module_0_stmt_59396;lo_module_0_stmt_59445;lo_module_0_stmt_59395;lo_module_0_stmt_59446;lo_module_0_stmt_59604;lo_module_0_stmt_59394;lo_module_0_stmt_59448;lo_module_0_stmt_59605;lo_module_0_stmt_59611;lo_module_0_stmt_59612;lo_module_0_stmt_59613;lo_module_0_stmt_59617;lo_module_0_stmt_59510;lo_module_0_stmt_59513;lo_module_0_stmt_59517;lo_module_0_stmt_59518;lo_module_0_stmt_59519;lo_module_0_stmt_59536;lo_module_0_stmt_59527;lo_module_0_stmt_59532;lo_module_0_stmt_59534;lo_module_0_stmt_59535;lo_module_0_stmt_59537;lo_module_0_stmt_59538;lo_module_0_stmt_59542;lo_module_0_stmt_59554;lo_module_0_stmt_59555;lo_module_0_stmt_59545;lo_module_0_stmt_59551;lo_module_0_stmt_59556;lo_module_0_stmt_59557;lo_module_0_stmt_59558;lo_module_0_stmt_59552;lo_module_0_stmt_59553;lo_module_0_stmt_59559;lo_module_0_stmt_59560;lo_module_0_stmt_59561;lo_module_0_stmt_59618;lo_module_0_stmt_59619;lo_module_0_stmt_59458;lo_module_0_stmt_59461;lo_module_0_stmt_59465;lo_module_0_stmt_59466;lo_module_0_stmt_59467;lo_module_0_stmt_59484;lo_module_0_stmt_59475;lo_module_0_stmt_59480;lo_module_0_stmt_59482;lo_module_0_stmt_59483;lo_module_0_stmt_59485;lo_module_0_stmt_59486;lo_module_0_stmt_59490;lo_module_0_stmt_59502;lo_module_0_stmt_59503;lo_module_0_stmt_59493;lo_module_0_stmt_59499;lo_module_0_stmt_59504;lo_module_0_stmt_59505;lo_module_0_stmt_59506;lo_module_0_stmt_59500;lo_module_0_stmt_59501;lo_module_0_stmt_59507;lo_module_0_stmt_59508;lo_module_0_stmt_59509;lo_module_0_stmt_59614;lo_module_0_stmt_59402;lo_module_0_stmt_59405;lo_module_0_stmt_59409;lo_module_0_stmt_59410;lo_module_0_stmt_59411;lo_module_0_stmt_59429;lo_module_0_stmt_59419;lo_module_0_stmt_59424;lo_module_0_stmt_59426;lo_module_0_stmt_59428;lo_module_0_stmt_59430;lo_module_0_stmt_59431;lo_module_0_stmt_59435;lo_module_0_stmt_59450;lo_module_0_stmt_59451;lo_module_0_stmt_59438;lo_module_0_stmt_59444;lo_module_0_stmt_59452;lo_module_0_stmt_59453;lo_module_0_stmt_59454;lo_module_0_stmt_59447;lo_module_0_stmt_59449;lo_module_0_stmt_59455;lo_module_0_stmt_59456;lo_module_0_stmt_59457;lo_module_0_stmt_59615;lo_module_0_stmt_59616;lo_module_0_stmt_59620;lo_module_0_stmt_59621;lo_module_0_stmt_59622].
Definition positions : seq nat := [::59562;59565;59569;59570;59571;59588;59579;59584;59586;59397;59400;59427;59587;59589;59590;59594;59606;59607;59597;59603;59608;59609;59610;59389;59391;59392;59393;59396;59445;59395;59446;59604;59394;59448;59605;59611;59612;59613;59617;59510;59513;59517;59518;59519;59536;59527;59532;59534;59535;59537;59538;59542;59554;59555;59545;59551;59556;59557;59558;59552;59553;59559;59560;59561;59618;59619;59458;59461;59465;59466;59467;59484;59475;59480;59482;59483;59485;59486;59490;59502;59503;59493;59499;59504;59505;59506;59500;59501;59507;59508;59509;59614;59402;59405;59409;59410;59411;59429;59419;59424;59426;59428;59430;59431;59435;59450;59451;59438;59444;59452;59453;59454;59447;59449;59455;59456;59457;59615;59616;59620;59621;59622].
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
End DUTMemoryRequestPipelineHitBindings.
