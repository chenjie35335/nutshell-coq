From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module MemoryQueueEnqueueBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(9236%num,Fuint 1);(9230%num,Fuint 7);(9234%num,Fuint 1);(9228%num,Fuint 1);(9208%num,Fuint 7);(9226%num,Fuint 1);(9245%num,Fuint 1);(9242%num,Fuint 64);(9244%num,Fuint 1);(9240%num,Fuint 1);(9209%num,Fuint 64);(9254%num,Fuint 1);(9251%num,Fuint 64);(9253%num,Fuint 1);(9249%num,Fuint 1);(9210%num,Fuint 64);(9319%num,Fuint 1);(9313%num,Fuint 7);(9317%num,Fuint 1);(9311%num,Fuint 1);(9291%num,Fuint 7);(9309%num,Fuint 1);(9337%num,Fuint 1);(9334%num,Fuint 64);(9336%num,Fuint 1);(9332%num,Fuint 1);(9293%num,Fuint 64)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55054;lo_module_0_stmt_55056;lo_module_0_stmt_55057;lo_module_0_stmt_55058;lo_module_0_stmt_55060;lo_module_0_stmt_55088;lo_module_0_stmt_55089;lo_module_0_stmt_55091;lo_module_0_stmt_55092;lo_module_0_stmt_55104;lo_module_0_stmt_55105;lo_module_0_stmt_55107;lo_module_0_stmt_55108;lo_module_0_stmt_55165;lo_module_0_stmt_55167;lo_module_0_stmt_55168;lo_module_0_stmt_55169;lo_module_0_stmt_55170;lo_module_0_stmt_55171;lo_module_0_stmt_55199;lo_module_0_stmt_55200;lo_module_0_stmt_55202;lo_module_0_stmt_55203;lo_module_0_stmt_55207;lo_module_0_stmt_55208;lo_module_0_stmt_55210;lo_module_0_stmt_55211;lo_module_0_stmt_55215;lo_module_0_stmt_55216;lo_module_0_stmt_55218;lo_module_0_stmt_55219].
Definition positions : seq nat := [::55054;55056;55057;55058;55060;55088;55089;55091;55092;55104;55105;55107;55108;55165;55167;55168;55169;55170;55171;55199;55200;55202;55203;55207;55208;55210;55211;55215;55216;55218;55219].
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
End MemoryQueueEnqueueBindings.
