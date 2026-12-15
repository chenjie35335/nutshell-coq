From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTMemoryRequestPipelineQueryReadyBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(3643%num,Fuint 1);(3642%num,Fuint 1);(3616%num,Fuint 1);(3610%num,Fuint 1);(3713%num,Fuint 1);(106%num,Fuint 1);(3622%num,Fuint 1);(3598%num,Fuint 1)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_60223;lo_module_0_stmt_60224;lo_module_0_stmt_60225;lo_module_0_stmt_60226;lo_module_0_stmt_60227;lo_module_0_stmt_60228;lo_module_0_stmt_60216;lo_module_0_stmt_60217;lo_module_0_stmt_60218;lo_module_0_stmt_60219;lo_module_0_stmt_60220;lo_module_0_stmt_60221;lo_module_0_stmt_60222;lo_module_0_stmt_60229;lo_module_0_stmt_61382;lo_module_0_stmt_61383;lo_module_0_stmt_61411;lo_module_0_stmt_59723;lo_module_0_stmt_59725;lo_module_0_stmt_59727;lo_module_0_stmt_59728;lo_module_0_stmt_59729;lo_module_0_stmt_59621;lo_module_0_stmt_59622;lo_module_0_stmt_59730;lo_module_0_stmt_59732;lo_module_0_stmt_59733;lo_module_0_stmt_59784;lo_module_0_stmt_59786;lo_module_0_stmt_59787;lo_module_0_stmt_59788;lo_module_0_stmt_59789;lo_module_0_stmt_59790;lo_module_0_stmt_59822;lo_module_0_stmt_59824;lo_module_0_stmt_59825;lo_module_0_stmt_59826;lo_module_0_stmt_59827;lo_module_0_stmt_59828;lo_module_0_stmt_59829;lo_module_0_stmt_59830;lo_module_0_stmt_59831;lo_module_0_stmt_59832;lo_module_0_stmt_59833;lo_module_0_stmt_59834;lo_module_0_stmt_59835;lo_module_0_stmt_59836;lo_module_0_stmt_59839;lo_module_0_stmt_59840;lo_module_0_stmt_59841;lo_module_0_stmt_59842;lo_module_0_stmt_59843;lo_module_0_stmt_59845;lo_module_0_stmt_59847;lo_module_0_stmt_59848;lo_module_0_stmt_59849;lo_module_0_stmt_59850;lo_module_0_stmt_59731;lo_module_0_stmt_59851;lo_module_0_stmt_59852;lo_module_0_stmt_59853;lo_module_0_stmt_59854;lo_module_0_stmt_59855;lo_module_0_stmt_59856;lo_module_0_stmt_59857;lo_module_0_stmt_59858;lo_module_0_stmt_59859;lo_module_0_stmt_59860;lo_module_0_stmt_59861;lo_module_0_stmt_59862;lo_module_0_stmt_59863;lo_module_0_stmt_59864;lo_module_0_stmt_59865;lo_module_0_stmt_59866;lo_module_0_stmt_60719].
Definition positions : seq nat := [::60223;60224;60225;60226;60227;60228;60216;60217;60218;60219;60220;60221;60222;60229;61382;61383;61411;59723;59725;59727;59728;59729;59621;59622;59730;59732;59733;59784;59786;59787;59788;59789;59790;59822;59824;59825;59826;59827;59828;59829;59830;59831;59832;59833;59834;59835;59836;59839;59840;59841;59842;59843;59845;59847;59848;59849;59850;59731;59851;59852;59853;59854;59855;59856;59857;59858;59859;59860;59861;59862;59863;59864;59865;59866;60719].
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
End DUTMemoryRequestPipelineQueryReadyBindings.
