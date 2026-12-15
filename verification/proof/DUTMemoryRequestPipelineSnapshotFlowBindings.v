From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
From NutProof Require DUTMemoryRequestPipelineSnapshotBindings.
Module DUTMemoryRequestPipelineSnapshotFlowBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(3564%num,Fuint 39);(104%num,Fuint 39);(3568%num,Fuint 121);(3740%num,Fuint 121);(3570%num,Fuint 121);(3742%num,Fuint 121);(3572%num,Fuint 121);(3743%num,Fuint 121);(3574%num,Fuint 121);(3744%num,Fuint 121)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_61417;lo_module_0_stmt_61387;lo_module_0_stmt_61386;lo_module_0_stmt_61385;lo_module_0_stmt_61384].
Definition positions : seq nat := [::61417;61387;61386;61385;61384].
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

Definition gate(l:DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.lane):VarOrder.T:=match l with DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Address=>3726%num | DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry3=>3741%num | DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry2=>3741%num | DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry1=>3741%num | DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry0=>3741%num end.
Definition data(l:DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.lane):VarOrder.T:=match l with DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Address=>104%num | DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry3=>3740%num | DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry2=>3742%num | DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry1=>3743%num | DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.Entry0=>3744%num end.
Definition body(l:DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.lane):fexpr VarOrder.T:= @Emux VarOrder.T(@Eref VarOrder.T(gate l))(@Eref VarOrder.T(data l))(@Eref VarOrder.T(DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.reg l)).
Lemma node_member l:List.In(@Snode VarOrder.T(DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.next_node l)(body l))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. destruct l.
 - exact(statement_by_index 0(erefl true)).
 - exact(statement_by_index 1(erefl true)).
 - exact(statement_by_index 2(erefl true)).
 - exact(statement_by_index 3(erefl true)).
 - exact(statement_by_index 4(erefl true)).
Qed.
Lemma data_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)l:TE.vtyp(data l)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.width l).
Proof. destruct l;apply wire_type;cbn[wires List.In];tauto. Qed.
Lemma reg_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)l:TE.vtyp(DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.reg l)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(DUTMemoryRequestPipelineSnapshotBindings.DUTMemoryRequestPipelineSnapshotBindings.width l).
Proof. destruct l;apply wire_type;cbn[wires List.In];tauto. Qed.
End DUTMemoryRequestPipelineSnapshotFlowBindings.
