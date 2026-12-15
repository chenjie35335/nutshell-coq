From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView LoInputKeys RFWriteCone LoExpressionFacts.
Module ICP.



Definition wires : seq (VarOrder.T * fgtyp) :=
 [::(8379%num,Fuint 1);(8030%num,Fuint 1);(8009%num,Fuint 1);(8318%num,Fuint 1);(7952%num,Fuint 1);(7953%num,Fuint 1)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16580;lo_module_0_stmt_21758;lo_module_0_stmt_56474;lo_module_0_stmt_21759;lo_module_0_stmt_55863;lo_module_0_stmt_56530;lo_module_0_stmt_21709;lo_module_0_stmt_21710;lo_module_0_stmt_21711;lo_module_0_stmt_55995;lo_module_0_stmt_56112].
Definition positions : seq nat := [::16580;21758;56474;21759;55863;56530;21709;21710;21711;55995;56112].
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
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In (identifier,Fuint 1) wires -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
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
 { rewrite Sink (wire_type choices phase previous inputs states view sink Member) dut_fit_uint_low size_low. reflexivity. }
 destruct (Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) as [|b [|c rest]] eqn:E; cbn in Width; try discriminate.
 by exists b.
Qed.
(* A younger instruction can be captured while EX is occupied only when EX
   advances to WB in this cycle. This is a handshake fact, independent of
   reset/flush: those signals decide validity of the captured payload later. *)
Theorem issue_capture_with_live_ex_advances_wb choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (8324%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc (8009%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc (8256%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false.
Proof.
 have T8379:TE.vtyp (8379%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T8030:TE.vtyp (8030%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T8009:TE.vtyp (8009%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T8318:TE.vtyp (8318%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T7952:TE.vtyp (7952%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have T7953:TE.vtyp (7953%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (wire_type choices phase previous inputs states view). cbn [wires List.In]; tauto. }
 have [b8379 B8379]:exists bit,Store.acc (8379%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
 { apply (connection_bit choices phase previous inputs states view (8379%num) (@Eref VarOrder.T (46008%num))).
   - cbn [wires List.In]; tauto.
   - cbn [statements List.In]; tauto. }
 have [b8009 B8009]:exists bit,Store.acc (8009%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
 { apply (connection_bit choices phase previous inputs states view (8009%num) (@Eref VarOrder.T (7680%num))).
   - cbn [wires List.In]; tauto.
   - cbn [statements List.In]; tauto. }
 have [b8318 B8318]:exists bit,Store.acc (8318%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
 { apply (connection_bit choices phase previous inputs states view (8318%num) (@Eref VarOrder.T (41702%num))).
   - cbn [wires List.In]; tauto.
   - cbn [statements List.In]; tauto. }
 have [w [E W]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (7952%num) (@Econst VarOrder.T (Fuint 1) [::true]) ltac:(member).
 change (Some [::true]=Some w) in E. have Eq:=Some_inj E. subst w.
 rewrite T7952 in W. change (Store.acc (7952%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in W.
 clear E.
 have [w [E W3]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (7953%num) (@Eref VarOrder.T (7952%num)) ltac:(member).
 change (Some (Store.acc (7952%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in E.
 have Eq:=Some_inj E. rewrite -Eq T7953 W in W3.
 change (Store.acc (7953%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in W3.
 clear E Eq w.
 have Eq41749:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41749%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8009%num)) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member).
 have [T41749 E41749]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41749 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41749. 
 change (TE.vtyp (41749%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41749.
 rewrite value_binary in E41749. cbn [LoFirrtl.type_of_fexpr] in E41749.
 rewrite T8009 !NutProof.RFWriteCone.RFWriteCone.value_ref B8009 in E41749.
 have B41749:Store.acc (41749%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::~~b8009].
 { rewrite E41749. destruct b8009. all: reflexivity. }
 have Eq41748:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41748%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (7953%num)) (@Eref VarOrder.T (8318%num))) ltac:(member).
 have [T41748 E41748]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41748 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41748. rewrite T7953 T8318 in T41748.
 change (TE.vtyp (41748%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41748.
 rewrite value_binary in E41748. cbn [LoFirrtl.type_of_fexpr] in E41748.
 rewrite T7953 T8318 !NutProof.RFWriteCone.RFWriteCone.value_ref W3 B8318 in E41748.
 have B41748:Store.acc (41748%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::b8318].
 { rewrite E41748. destruct b8318. all: reflexivity. }
 have Eq41703:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41703%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41749%num)) (@Eref VarOrder.T (41748%num))) ltac:(member).
 have [T41703 E41703]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41703 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41703. rewrite T41749 T41748 in T41703.
 change (TE.vtyp (41703%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41703.
 rewrite value_binary in E41703. cbn [LoFirrtl.type_of_fexpr] in E41703.
 rewrite T41749 T41748 !NutProof.RFWriteCone.RFWriteCone.value_ref B41749 B41748 in E41703.
 have B41703:Store.acc (41703%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::(~~b8009 || b8318)].
 { rewrite E41703. by destruct b8009; destruct b8318. }
 have [w [E Ready]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (8030%num) (@Eref VarOrder.T (41703%num)) ltac:(member).
 change (Some (Store.acc (41703%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in E.
 have Eq:=Some_inj E. rewrite -Eq T8030 B41703 in Ready.
 have B8030:Store.acc (8030%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::(~~b8009 || b8318)].
 { rewrite Ready. by destruct b8009; destruct b8318. }
 have Eq8324:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8324%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8379%num)) (@Eref VarOrder.T (8030%num))) ltac:(member).
 have [_ E8324]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq8324 Logic.eq_refl.
 rewrite value_binary in E8324. cbn [LoFirrtl.type_of_fexpr] in E8324.
 rewrite T8379 T8030 !NutProof.RFWriteCone.RFWriteCone.value_ref B8379 B8030 in E8324.
 have Eq8256:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8256%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8318%num)) (@Eref VarOrder.T (7952%num))) ltac:(member).
 have [_ E8256]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq8256 Logic.eq_refl.
 rewrite value_binary in E8256. cbn [LoFirrtl.type_of_fexpr] in E8256.
 rewrite T8318 T7952 !NutProof.RFWriteCone.RFWriteCone.value_ref B8318 W in E8256.
 rewrite E8324 B8009 E8256.
 by destruct b8009; destruct b8318; destruct b8379.
Qed.
Print Assumptions issue_capture_with_live_ex_advances_wb.
End ICP.
