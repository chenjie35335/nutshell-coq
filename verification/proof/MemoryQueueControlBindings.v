From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module MemoryQueueControlBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(9309%num,Fuint 1);(9307%num,Fuint 1);(9305%num,Fuint 1);(9302%num,Fuint 1);(9300%num,Fuint 1);(9294%num,Fuint 1);(9290%num,Fuint 1);(9226%num,Fuint 1);(9224%num,Fuint 1);(9222%num,Fuint 1);(9219%num,Fuint 1);(9217%num,Fuint 1);(9211%num,Fuint 1);(9207%num,Fuint 1)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55044;lo_module_0_stmt_55045;lo_module_0_stmt_55046;lo_module_0_stmt_55047;lo_module_0_stmt_55048;lo_module_0_stmt_55049;lo_module_0_stmt_55051;lo_module_0_stmt_55052;lo_module_0_stmt_55053;lo_module_0_stmt_55061;lo_module_0_stmt_55063;lo_module_0_stmt_55064;lo_module_0_stmt_55065;lo_module_0_stmt_55066;lo_module_0_stmt_55067;lo_module_0_stmt_55068;lo_module_0_stmt_55069;lo_module_0_stmt_55070;lo_module_0_stmt_55071;lo_module_0_stmt_55072;lo_module_0_stmt_55073;lo_module_0_stmt_55079;lo_module_0_stmt_55080;lo_module_0_stmt_55119;lo_module_0_stmt_55123;lo_module_0_stmt_55155;lo_module_0_stmt_55156;lo_module_0_stmt_55157;lo_module_0_stmt_55158;lo_module_0_stmt_55159;lo_module_0_stmt_55160;lo_module_0_stmt_55162;lo_module_0_stmt_55163;lo_module_0_stmt_55164;lo_module_0_stmt_55172;lo_module_0_stmt_55174;lo_module_0_stmt_55175;lo_module_0_stmt_55176;lo_module_0_stmt_55177;lo_module_0_stmt_55178;lo_module_0_stmt_55179;lo_module_0_stmt_55180;lo_module_0_stmt_55181;lo_module_0_stmt_55182;lo_module_0_stmt_55183;lo_module_0_stmt_55184;lo_module_0_stmt_55190;lo_module_0_stmt_55191;lo_module_0_stmt_55230;lo_module_0_stmt_55234].
Definition positions : seq nat := [::55044;55045;55046;55047;55048;55049;55051;55052;55053;55061;55063;55064;55065;55066;55067;55068;55069;55070;55071;55072;55073;55079;55080;55119;55123;55155;55156;55157;55158;55159;55160;55162;55163;55164;55172;55174;55175;55176;55177;55178;55179;55180;55181;55182;55183;55184;55190;55191;55230;55234].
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
End MemoryQueueControlBindings.
