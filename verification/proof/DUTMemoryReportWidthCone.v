From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTMemoryReportWidthCone.


Definition wires : seq (VarOrder.T * fgtyp) := [::(5%num,Fuint 7);(101%num,Fuint 3)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_63817;lo_module_0_stmt_63818;lo_module_0_stmt_63819;lo_module_0_stmt_63820;lo_module_0_stmt_63821;lo_module_0_stmt_63822;lo_module_0_stmt_63823;lo_module_0_stmt_63824;lo_module_0_stmt_63829;lo_module_0_stmt_63836;lo_module_0_stmt_63837;lo_module_0_stmt_63838;lo_module_0_stmt_63839;lo_module_0_stmt_63840;lo_module_0_stmt_63841;lo_module_0_stmt_63842;lo_module_0_stmt_63843;lo_module_0_stmt_63847].
Definition positions : seq nat := [::63817;63818;63819;63820;63821;63822;63823;63824;63829;63836;63837;63838;63839;63840;63841;63842;63843;63847].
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
End DUTMemoryReportWidthCone.
