From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTLSUIdleInputsBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(7574%num,Fuint 64);(7570%num,Fuint 64);(7966%num,Fuint 7);(41573%num,Fuint 1);(44938%num,Fuint 3);(41569%num,Fuint 7);(44954%num,Fuint 7);(7956%num,Fuint 64);(41571%num,Fuint 64);(7954%num,Fuint 64);(41570%num,Fuint 64);(44957%num,Fuint 64);(44959%num,Fuint 1);(44941%num,Fuint 1)].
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
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17909;lo_module_0_stmt_17932;lo_module_0_stmt_17947;lo_module_0_stmt_17962;lo_module_0_stmt_17979;lo_module_0_stmt_17987;lo_module_0_stmt_17995;lo_module_0_stmt_18003;lo_module_0_stmt_18012;lo_module_0_stmt_18022;lo_module_0_stmt_18032;lo_module_0_stmt_17879;lo_module_0_stmt_21629;lo_module_0_stmt_17885;lo_module_0_stmt_17886;lo_module_0_stmt_17978;lo_module_0_stmt_17986;lo_module_0_stmt_17994;lo_module_0_stmt_18002;lo_module_0_stmt_18011;lo_module_0_stmt_18021;lo_module_0_stmt_18031;lo_module_0_stmt_17852;lo_module_0_stmt_17853;lo_module_0_stmt_17883;lo_module_0_stmt_17884;lo_module_0_stmt_17976;lo_module_0_stmt_17984;lo_module_0_stmt_17992;lo_module_0_stmt_18000;lo_module_0_stmt_18009;lo_module_0_stmt_18019;lo_module_0_stmt_18029;lo_module_0_stmt_17854;lo_module_0_stmt_17855;lo_module_0_stmt_17856;lo_module_0_stmt_17857;lo_module_0_stmt_17858;lo_module_0_stmt_17859;lo_module_0_stmt_17860;lo_module_0_stmt_17861;lo_module_0_stmt_18067;lo_module_0_stmt_21946;lo_module_0_stmt_18102;lo_module_0_stmt_56527;lo_module_0_stmt_21944;lo_module_0_stmt_56529;lo_module_0_stmt_21945;lo_module_0_stmt_18100;lo_module_0_stmt_18099;lo_module_0_stmt_18112].
Definition positions : seq nat := [::17909;17932;17947;17962;17979;17987;17995;18003;18012;18022;18032;17879;21629;17885;17886;17978;17986;17994;18002;18011;18021;18031;17852;17853;17883;17884;17976;17984;17992;18000;18009;18019;18029;17854;17855;17856;17857;17858;17859;17860;17861;18067;21946;18102;56527;21944;56529;21945;18100;18099;18112].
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
End DUTLSUIdleInputsBindings.
