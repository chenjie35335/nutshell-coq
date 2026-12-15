From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module ReferenceNarrowLoadDataBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(9771%num,Fuint 64)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_32356;lo_module_0_stmt_32357;lo_module_0_stmt_32358;lo_module_0_stmt_32359;lo_module_0_stmt_32360;lo_module_0_stmt_32361;lo_module_0_stmt_32362;lo_module_0_stmt_32363;lo_module_0_stmt_32364;lo_module_0_stmt_32365;lo_module_0_stmt_32652;lo_module_0_stmt_32653;lo_module_0_stmt_32654;lo_module_0_stmt_32655;lo_module_0_stmt_32656;lo_module_0_stmt_32657;lo_module_0_stmt_32658;lo_module_0_stmt_32659;lo_module_0_stmt_32660;lo_module_0_stmt_32803;lo_module_0_stmt_32804;lo_module_0_stmt_32805;lo_module_0_stmt_32806;lo_module_0_stmt_32807;lo_module_0_stmt_32808;lo_module_0_stmt_32809;lo_module_0_stmt_32810;lo_module_0_stmt_32811;lo_module_0_stmt_32812;lo_module_0_stmt_33085;lo_module_0_stmt_33086;lo_module_0_stmt_33087;lo_module_0_stmt_33088;lo_module_0_stmt_33089;lo_module_0_stmt_33090;lo_module_0_stmt_33091;lo_module_0_stmt_33092;lo_module_0_stmt_33233;lo_module_0_stmt_33234;lo_module_0_stmt_33235;lo_module_0_stmt_33236;lo_module_0_stmt_33237;lo_module_0_stmt_33238;lo_module_0_stmt_33239;lo_module_0_stmt_33240;lo_module_0_stmt_33241;lo_module_0_stmt_33242;lo_module_0_stmt_33515;lo_module_0_stmt_33516;lo_module_0_stmt_33517;lo_module_0_stmt_33518;lo_module_0_stmt_33519;lo_module_0_stmt_33520;lo_module_0_stmt_33521;lo_module_0_stmt_33522;lo_module_0_stmt_33664;lo_module_0_stmt_33665;lo_module_0_stmt_33666;lo_module_0_stmt_33667;lo_module_0_stmt_33668;lo_module_0_stmt_33669;lo_module_0_stmt_33670;lo_module_0_stmt_33671;lo_module_0_stmt_33672;lo_module_0_stmt_33673;lo_module_0_stmt_33946;lo_module_0_stmt_33947;lo_module_0_stmt_33948;lo_module_0_stmt_33949;lo_module_0_stmt_33950;lo_module_0_stmt_34039;lo_module_0_stmt_34040;lo_module_0_stmt_34041;lo_module_0_stmt_34042;lo_module_0_stmt_34043;lo_module_0_stmt_34044;lo_module_0_stmt_34045;lo_module_0_stmt_34046;lo_module_0_stmt_34047;lo_module_0_stmt_34048;lo_module_0_stmt_34321;lo_module_0_stmt_34322;lo_module_0_stmt_34323;lo_module_0_stmt_34324;lo_module_0_stmt_34325;lo_module_0_stmt_36591;lo_module_0_stmt_36592;lo_module_0_stmt_36593;lo_module_0_stmt_36594;lo_module_0_stmt_36595;lo_module_0_stmt_36596;lo_module_0_stmt_36597;lo_module_0_stmt_36598;lo_module_0_stmt_36599;lo_module_0_stmt_36600;lo_module_0_stmt_36873;lo_module_0_stmt_36874;lo_module_0_stmt_36875;lo_module_0_stmt_36876;lo_module_0_stmt_36877].
Definition positions : seq nat := [::32356;32357;32358;32359;32360;32361;32362;32363;32364;32365;32652;32653;32654;32655;32656;32657;32658;32659;32660;32803;32804;32805;32806;32807;32808;32809;32810;32811;32812;33085;33086;33087;33088;33089;33090;33091;33092;33233;33234;33235;33236;33237;33238;33239;33240;33241;33242;33515;33516;33517;33518;33519;33520;33521;33522;33664;33665;33666;33667;33668;33669;33670;33671;33672;33673;33946;33947;33948;33949;33950;34039;34040;34041;34042;34043;34044;34045;34046;34047;34048;34321;34322;34323;34324;34325;36591;36592;36593;36594;36595;36596;36597;36598;36599;36600;36873;36874;36875;36876;36877].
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
End ReferenceNarrowLoadDataBindings.
