From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require MemoryWidthEnableBindings ReferenceStoreValidView ReferenceLoadValidView ReferenceMemoryValidWidth MemoryQueueStateCarry ParameterizedRFTransitionCone.
From NutProof Require ActualReferenceReset ActualReferenceResetBindings UIntForwardingFacts.
Module MemoryStoreAddressEnableWidthGate.




Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55382;lo_module_0_stmt_55374;lo_module_0_stmt_55383;lo_module_0_stmt_55375].
Definition positions : seq nat := [::55382;55374;55383;55375].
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
   + intros i In. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member'.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Ltac member := apply member_pending; cbn [statements List.In]; tauto.

Local Opaque lo_module_0_stmts.
Lemma reset_guards_equal {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 8778%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have[T18 E18]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9118%num _ ltac:(member)) Logic.eq_refl.
 have[T22 E22]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9126%num _ ltac:(member)) Logic.eq_refl.
 have Types:TE.vtyp 9126%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.vtyp 9118%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) by rewrite T22 T18.
 have Words:Store.acc 9126%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9118%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite E22 E18.
 have[_ E73]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8773%num _ ltac:(member)) Logic.eq_refl.
 have[_ E76]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8778%num _ ltac:(member)) Logic.eq_refl.
 rewrite !value_binary in E73,E76. cbn [LoFirrtl.type_of_fexpr] in E73,E76.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E73,E76.
 by rewrite E76 Types Words E73.
Qed.
Lemma canonical_8778:TE.vtyp 8778%num X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof.
 have Abstract:X0TypeEnvironment.X0TypeEnvironment.abstract_node_types 8778%num lo_module_0_stmts None=Some(Fuint 1) by vm_compute.
 unfold X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive:=X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct(size lo_module_0_stmts)as[|n]eqn:Count;first discriminate.
 rewrite X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact:=X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound 8778%num lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 by rewrite Abstract in Fact.
Qed.
Theorem address_enable_width_enable {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Proof.
 move=>Enabled.
 have VT:=NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_wire 8774%num ltac:(cbn[NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.wires List.In];tauto).
 have RT:=NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_node 8773%num ltac:(cbn[NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.nodes List.In];tauto).
 have Words:=reset_guards_equal view.
 unfold LoFormalVerification.LoFormalVerification.expr_true in Enabled |- *.
 change (LoFirrtl.type_of_fexpr lo_assert_80_enable X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1 /\
 LoFormalExpr.LoFormalExpr.formal_value choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_assert_80_enable(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Enabled.
 change (LoFirrtl.type_of_fexpr lo_assert_78_enable X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1 /\
 LoFormalExpr.LoFormalExpr.formal_value choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)lo_assert_78_enable(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true]).

 remember X0TypeEnvironment.X0TypeEnvironment.canonical_types as te eqn:Types in *.
 have T76:TE.vtyp 8778%num te=Fuint 1 by rewrite Types;exact canonical_8778.
 destruct Enabled as[Typ Value]. split.
 - unfold lo_assert_78_enable. cbn[LoFirrtl.type_of_fexpr]. by rewrite VT RT.
 - rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_78_enable choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)te Logic.eq_refl).
   rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_80_enable choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)te Logic.eq_refl)in Value.
   unfold lo_assert_78_enable. unfold lo_assert_80_enable in Value.
   rewrite !value_binary. rewrite !value_binary in Value.
   cbv beta iota zeta delta[LoFirrtl.type_of_fexpr]. cbv beta iota zeta delta[LoFirrtl.type_of_fexpr]in Value.
   rewrite VT RT. rewrite VT T76 in Value.
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Words in Value.
   rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. exact Value.
Qed.
Print Assumptions address_enable_width_enable.
Lemma address_false_not_enabled choices phase state:
 Store.acc 8774%num(LoCircuit.LoCircuit.current_values state)=[::false] ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable state.
Proof.
 move=> Zero Enabled.
 have VT:=MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_wire 8774%num ltac:(cbn[MemoryWidthEnableBindings.MemoryWidthEnableBindings.wires List.In];tauto).
 have RT:=canonical_8778.
 unfold LoFormalVerification.LoFormalVerification.expr_true in Enabled.
 change(LoFirrtl.type_of_fexpr lo_assert_80_enable X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1 /\
 LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_assert_80_enable(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Enabled.
 remember X0TypeEnvironment.X0TypeEnvironment.canonical_types as te eqn:Types in *.

 destruct Enabled as[_ Value].
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_80_enable choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 80)(LoCircuit.LoCircuit.current_values state)te Logic.eq_refl)in Value.
 unfold lo_assert_80_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[LoFirrtl.type_of_fexpr]in Value. rewrite VT RT in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change (Some (andB (andB [::false] (Store.acc 8778%num (LoCircuit.LoCircuit.current_values state))) [::true]) = Some [::true]) in Value.
 injection Value as Equal. have Head:=f_equal(@head bool false)Equal.
 rewrite !UIntForwardingFacts.UIntForwardingFacts.head_andB in Head. discriminate Head.
Qed.
Print Assumptions address_false_not_enabled.
End MemoryStoreAddressEnableWidthGate.
