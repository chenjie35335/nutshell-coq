From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone UIntNodeEquality LoRootInstances.
Module MemoryStoreAddressAssertionBridge.
Definition positions := [::55373].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55373].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(9128%num,Fuint 64);(9127%num,Fuint 64)].
Lemma pending_filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Definition predicates : seq VarOrder.T := [::8777%num].
Lemma predicate_abstract : all (fun identifier=>X0TypeEnvironment.X0TypeEnvironment.abstract_node_types identifier lo_module_0_stmts None == Some (Fuint 1)) predicates=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. have Full:=member st Member.
 have Kept:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions field_type.
Print Assumptions statement_pending.
Lemma canonical_predicate identifier : List.In identifier predicates -> TE.vtyp identifier X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof.
 move=> Member. have /eqP Abstract:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ predicate_abstract Member.
 unfold X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive:=X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact:=X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound identifier lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite Abstract in Fact. exact Fact.
Qed.
Theorem write_predicate {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9128%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (9127%num)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc (8777%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Equal.
 have Left:=field_type view (9128%num) (Fuint 64) ltac:(cbn [typed_fields List.In];tauto).
 have Right:=field_type view (9127%num) (Fuint 64) ltac:(cbn [typed_fields List.In];tauto).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8777%num)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (9128%num)) (@Eref VarOrder.T (9127%num)))
 ltac:(apply statement_pending;cbn [statements List.In];tauto).
 exact (UIntNodeEquality.UIntNodeEquality.equal_node choices phase [::] _ _ (8777%num) (9128%num) (9127%num) 64 Left Right Equal Node).
Qed.
Theorem write_from_address_equality {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 (LoFormalVerification.LoFormalVerification.expr_true choices phase [::] (LoFormalExpr.LoFormalExpr.PropertyEnable 80) lo_module_0_ports lo_module_0_stmts lo_assert_80_enable (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 Store.acc (9128%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (9127%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 lo_assert_backend_wbu_checker_assert_17_80 choices phase states.
Proof.
 move=> Widths. unfold lo_assert_backend_wbu_checker_assert_17_80.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0] lo_module_0_ports lo_module_0_stmts 80 choices phase lo_assert_80_enable lo_assert_80_predicate states x0_top_lookup x0_instance_free)).
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=> Enabled.
 unfold LoFormalVerification.LoFormalVerification.expr_true. fold X0TypeEnvironment.X0TypeEnvironment.canonical_types. split.
 - change (TE.vtyp (8777%num) X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1).
   apply canonical_predicate. cbn [predicates List.In];tauto.
 - change (Some(Store.acc (8777%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some [::true]).
   rewrite (write_predicate view (Widths Enabled)). reflexivity.
Qed.
Print Assumptions write_from_address_equality.
End MemoryStoreAddressAssertionBridge.
