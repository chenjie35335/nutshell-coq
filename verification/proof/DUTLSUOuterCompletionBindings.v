From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTLSUOuterCompletionBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(44938%num,Fuint 3);(41561%num,Fuint 1);(41526%num,Fuint 1);(41523%num,Fuint 1);(44972%num,Fuint 1);(44971%num,Fuint 1);(45035%num,Fuint 1);(41573%num,Fuint 1);(41741%num,Fuint 1);(44952%num,Fuint 1)].
Lemma initial_types : all NutProof.X0TypeEnvironment.X0TypeEnvironment.wire_initial_check wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_full : all (fun kv=>all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_pending : all (fun kv=>all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) wires = true.
Proof.
 apply (@NutProof.X0TypeEnvironment.X0TypeEnvironment.all_implication (VarOrder.T * fgtyp)
  (fun kv=>all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts)
  (fun kv=>all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) wires); [|exact outside_full].
 intros kv Outside. unfold firrtl.LoCircuit.LoCircuit.pending.
 exact (@NutProof.X0TypeEnvironment.X0TypeEnvironment.all_filter_preserve firrtl.LoCircuit.LoCircuit.stmt (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) _ lo_module_0_stmts Outside).
Qed.
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17934;lo_module_0_stmt_17949;lo_module_0_stmt_17964;lo_module_0_stmt_17982;lo_module_0_stmt_17990;lo_module_0_stmt_17998;lo_module_0_stmt_18006;lo_module_0_stmt_18015;lo_module_0_stmt_18025;lo_module_0_stmt_17874;lo_module_0_stmt_17864;lo_module_0_stmt_17865;lo_module_0_stmt_17875;lo_module_0_stmt_17889;lo_module_0_stmt_18035;lo_module_0_stmt_18039;lo_module_0_stmt_18040;lo_module_0_stmt_18041;lo_module_0_stmt_18043;lo_module_0_stmt_17879;lo_module_0_stmt_17761;lo_module_0_stmt_18086;lo_module_0_stmt_18087;lo_module_0_stmt_18075].
Definition positions : seq nat := [::17934;17949;17964;17982;17990;17998;18006;18015;18025;17874;17864;17865;17875;17889;18035;18039;18040;18041;18043;17879;17761;18086;18087;18075].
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
   + intros i In. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member'.
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Ltac member := apply member_pending; cbn [statements List.In]; tauto.
Lemma wire_type choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In (identifier,Fuint width) wires -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=> Member.
 have Initial:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ outside_pending Member.
 cbn [NutProof.X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 have Frame:TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.find identifier (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
 have Converted:=type_find_congruence identifier _ _ Frame.
 by rewrite Converted Initial.
Qed.
Print Assumptions wire_type.
Lemma statement_by_index index : index < size statements -> List.In(nth (@Sskip VarOrder.T) statements index)(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intro Bound. apply member_pending. exact(nth_list_member firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) statements index Bound). Qed.
End DUTLSUOuterCompletionBindings.
