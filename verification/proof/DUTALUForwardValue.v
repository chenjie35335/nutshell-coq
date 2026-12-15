From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView LoInputKeys RFWriteCone LoExpressionFacts.
Module AFV.



Definition wires : seq (VarOrder.T * fgtyp) := [::(7951%num,Fuint 1);(8009%num,Fuint 1);(7967%num,Fuint 3);(41621%num,Fuint 1);(41744%num,Fuint 1);(41616%num,Fuint 1);(41695%num,Fuint 64);(41694%num,Fuint 64);(8016%num,Fuint 64);(8017%num,Fuint 64)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21631;lo_module_0_stmt_21632;lo_module_0_stmt_21633;lo_module_0_stmt_21634;lo_module_0_stmt_21755;lo_module_0_stmt_21896;lo_module_0_stmt_17348;lo_module_0_stmt_21900;lo_module_0_stmt_21712;lo_module_0_stmt_21713;lo_module_0_stmt_21832;lo_module_0_stmt_56469;lo_module_0_stmt_56474;lo_module_0_stmt_56531].
Definition positions : seq nat := [::21631;21632;21633;21634;21755;21896;17348;21900;21712;21713;21832;56469;56474;56531].
Lemma selected_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun i=>i<size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter : all x0_pending_filter statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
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
Lemma connection_bit choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink body :
 List.In (sink,Fuint 1) wires -> List.In (@Sfcnct VarOrder.T sink body) statements ->
 exists bit,Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
Proof.
 move=> Member Connection.
 have [word [Value Sink]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view sink body (member_pending _ Connection).
 have Width:size(Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 1.
 { rewrite Sink (wire_type choices phase previous inputs states view sink 1 Member) dut_fit_uint_low size_low. reflexivity. }
 destruct (Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) as [|b [|c rest]] eqn:E; cbn in Width; try discriminate.
 by exists b.
Qed.
Lemma fit_idempotent width word : firrtl.LoCircuit.LoCircuit.fit (Fuint width) (firrtl.LoCircuit.LoCircuit.fit (Fuint width) word)=firrtl.LoCircuit.LoCircuit.fit (Fuint width) word.
Proof. rewrite !dut_fit_uint_low. apply low_low. exact (leqnn width). Qed.
Theorem alu_forward_value_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8009%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 Store.acc (7967%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 0 ->
 is_zero(Store.acc (7951%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc (8017%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64)(Store.acc (41695%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Live FU NoFlush.
 have T7951:TE.vtyp (7951%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T8009:TE.vtyp (8009%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T7967:TE.vtyp (7967%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T41621:TE.vtyp (41621%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T41744:TE.vtyp (41744%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T41616:TE.vtyp (41616%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T41695:TE.vtyp (41695%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T41694:TE.vtyp (41694%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T8016:TE.vtyp (8016%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T8017:TE.vtyp (8017%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have [b B]:exists bit,Store.acc (8009%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
 { apply (connection_bit choices phase previous inputs states view (8009%num) (@Eref VarOrder.T (7680%num))).
   - cbn [wires List.In]; tauto.
   - cbn [statements List.In]; tauto. }
 have B8009:Store.acc (8009%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
 { rewrite B in Live. destruct b; try discriminate; exact B. }
 clear b B.
 have [b B]:exists bit,Store.acc (7951%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
 { apply (connection_bit choices phase previous inputs states view (7951%num) (@Eref VarOrder.T (7950%num))).
   - cbn [wires List.In]; tauto.
   - cbn [statements List.In]; tauto. }
 have B7951:Store.acc (7951%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
 { rewrite B in NoFlush. destruct b; try discriminate; exact B. }
 clear b B.
 have Eq41823:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41823%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member).
 have [T41823 E41823]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41823 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41823. 
 change (TE.vtyp (41823%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41823.
 rewrite value_binary in E41823. cbn [LoFirrtl.type_of_fexpr] in E41823.
 rewrite T7967 !NutProof.RFWriteCone.RFWriteCone.value_ref FU in E41823.
 change (Store.acc (41823%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41823.
 have Eq41822:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41822%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41823%num)) (@Eref VarOrder.T (8009%num))) ltac:(member).
 have [T41822 E41822]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41822 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41822. rewrite T41823 T8009 in T41822.
 change (TE.vtyp (41822%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41822.
 rewrite value_binary in E41822. cbn [LoFirrtl.type_of_fexpr] in E41822.
 rewrite T41823 T8009 !NutProof.RFWriteCone.RFWriteCone.value_ref E41823 B8009 in E41822.
 change (Store.acc (41822%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41822.
 have Eq41821:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41821%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member).
 have [T41821 E41821]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41821 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41821. 
 change (TE.vtyp (41821%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41821.
 rewrite value_binary in E41821. cbn [LoFirrtl.type_of_fexpr] in E41821.
 rewrite T7951 !NutProof.RFWriteCone.RFWriteCone.value_ref B7951 in E41821.
 change (Store.acc (41821%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41821.
 have Eq41706:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41706%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41822%num)) (@Eref VarOrder.T (41821%num))) ltac:(member).
 have [T41706 E41706]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41706 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41706. rewrite T41822 T41821 in T41706.
 change (TE.vtyp (41706%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41706.
 rewrite value_binary in E41706. cbn [LoFirrtl.type_of_fexpr] in E41706.
 rewrite T41822 T41821 !NutProof.RFWriteCone.RFWriteCone.value_ref E41822 E41821 in E41706.
 change (Store.acc (41706%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41706.
 have Eq41620:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41620%num) (@Eref VarOrder.T (41706%num)) ltac:(member).
 have [T41620 E41620]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41620 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41620. rewrite T41706 in T41620.
 cbn [LoFirrtl.type_of_fexpr] in E41620. rewrite T41706 NutProof.RFWriteCone.RFWriteCone.value_ref E41706 in E41620.
 change (Store.acc (41620%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41620.
 have [w [Eval E41621]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41621%num) (@Eref VarOrder.T (41620%num)) ltac:(member).
 change (Some (Store.acc (41620%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal T41621 E41620 in E41621.
 change (Store.acc (41621%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41621.
 clear Eval Equal w.
 have [w [Eval E41744]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41744%num) (@Eref VarOrder.T (41621%num)) ltac:(member).
 change (Some (Store.acc (41621%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal T41744 E41621 in E41744.
 change (Store.acc (41744%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41744.
 clear Eval Equal w.
 have [w [Eval E41616]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41616%num) (@Econst VarOrder.T (Fuint 1) [::true]) ltac:(member).
 change (Some [::true]=Some w) in Eval. have Equal:=Some_inj Eval. subst w.
 rewrite T41616 in E41616.
 change (Store.acc (41616%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41616.
 clear Eval.
 have Eq41747:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41747%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41616%num)) (@Eref VarOrder.T (41744%num))) ltac:(member).
 have [T41747 E41747]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41747 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41747. rewrite T41616 T41744 in T41747.
 change (TE.vtyp (41747%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41747.
 rewrite value_binary in E41747. cbn [LoFirrtl.type_of_fexpr] in E41747.
 rewrite T41616 T41744 !NutProof.RFWriteCone.RFWriteCone.value_ref E41616 E41744 in E41747.
 change (Store.acc (41747%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41747.
 have Eq41684:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41684%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (41747%num)) (@Eref VarOrder.T (41695%num)) (@Eref VarOrder.T (41694%num))) ltac:(member).
 have [_ E41684]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41684 Logic.eq_refl.
 rewrite NutProof.RFWriteCone.RFWriteCone.value_mux in E41684. cbn [LoFirrtl.type_of_fexpr] in E41684.
 rewrite T41695 T41694 !NutProof.RFWriteCone.RFWriteCone.value_ref E41747 in E41684.
 change (Store.acc (41684%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64)(zext 0 (Store.acc (41695%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in E41684.
 rewrite zext0 in E41684.
 have [w [Eval E8016]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (8016%num) (@Eref VarOrder.T (41684%num)) ltac:(member).
 change (Some (Store.acc (41684%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal T8016 E41684 fit_idempotent in E8016.
 clear Eval Equal w.
 have [w [Eval E8017]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (8017%num) (@Eref VarOrder.T (8016%num)) ltac:(member).
 change (Some (Store.acc (8016%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal T8017 E8016 fit_idempotent in E8017.
 clear Eval Equal w.
 exact E8017.
Qed.
Print Assumptions alu_forward_value_in_view.
End AFV.
