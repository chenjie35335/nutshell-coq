From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require MemoryWidthEnableBindings ReferenceStoreValidView ReferenceLoadValidView ReferenceMemoryValidWidth MemoryQueueStateCarry ParameterizedRFTransitionCone.
Module MemoryWidthEnableReferenceValid.



Local Opaque lo_module_0_stmts.
Theorem write_enable_valid {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 OX_P.expr_true choices phase [::](OX_F.PropertyEnable 78) lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 intros Enabled.
 have VT:=NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_wire 8774%num ltac:(cbn[NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.wires List.In];tauto).
 have RT:=NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_node 8773%num ltac:(cbn[NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.nodes List.In];tauto).
 have [_ [ValidSize _]]:=ReferenceStoreValidView.ReferenceStoreValidView.field_8774 view.
 have [_ ResetValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.statement_by_index 0 Logic.eq_refl)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in ResetValue.
 have ResetSize:size(Store.acc 8773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
 { by rewrite ResetValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have [v ValidWord]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ ValidSize.
 have [r ResetWord]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ ResetSize.
 unfold OX_P.expr_true in Enabled. fold OX_T.canonical_types in Enabled.
 destruct Enabled as [_ Value].
 rewrite (OX_F.invalid_free_value lo_assert_78_enable choices phase [::](OX_F.PropertyEnable 78)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) OX_T.canonical_types Logic.eq_refl) in Value.
 unfold lo_assert_78_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[OX_L.type_of_fexpr] in Value. rewrite VT RT in Value.
 change (Some(OX_L.ebinop_op Band(Fuint 1)(Fuint 1)
 (OX_L.ebinop_op Band(Fuint 1)(Fuint 1)
 (OX_L.ebinop_op Band(Fuint 1)(Fuint 1)[::true](Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (Store.acc 8773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))[::true])=Some[::true]) in Value.
 rewrite ValidWord ResetWord in Value.
 destruct v; first by rewrite ValidWord.
 change (Some[::false]=Some[::true]) in Value. discriminate Value.
Qed.
Corollary write_enable_width_nonzero {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 OX_P.expr_true choices phase [::](OX_F.PropertyEnable 78) lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 9119%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. intros Enabled. exact(ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.write_valid_width_nonzero view (write_enable_valid view Enabled)). Qed.
Print Assumptions write_enable_valid.
Theorem read_enable_valid {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 OX_P.expr_true choices phase [::](OX_F.PropertyEnable 81) lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 intros Enabled.
 have VT:=NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_wire 8781%num ltac:(cbn[NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.wires List.In];tauto).
 have RT:=NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.canonical_node 8780%num ltac:(cbn[NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.nodes List.In];tauto).
 have [_ [ValidSize _]]:=ReferenceLoadValidView.ReferenceLoadValidView.field_8781 view.
 have [_ ResetValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.statement_by_index 1 Logic.eq_refl)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in ResetValue.
 have ResetSize:size(Store.acc 8780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
 { by rewrite ResetValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have [v ValidWord]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ ValidSize.
 have [r ResetWord]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ ResetSize.
 unfold OX_P.expr_true in Enabled. fold OX_T.canonical_types in Enabled.
 destruct Enabled as [_ Value].
 rewrite (OX_F.invalid_free_value lo_assert_81_enable choices phase [::](OX_F.PropertyEnable 81)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) OX_T.canonical_types Logic.eq_refl) in Value.
 unfold lo_assert_81_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[OX_L.type_of_fexpr] in Value. rewrite VT RT in Value.
 change (Some(OX_L.ebinop_op Band(Fuint 1)(Fuint 1)
 (OX_L.ebinop_op Band(Fuint 1)(Fuint 1)
 (OX_L.ebinop_op Band(Fuint 1)(Fuint 1)[::true](Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (Store.acc 8780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))[::true])=Some[::true]) in Value.
 rewrite ValidWord ResetWord in Value.
 destruct v; first by rewrite ValidWord.
 change (Some[::false]=Some[::true]) in Value. discriminate Value.
Qed.
Corollary read_enable_width_nonzero {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 OX_P.expr_true choices phase [::](OX_F.PropertyEnable 81) lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 9135%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. intros Enabled. exact(ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.read_valid_width_nonzero view (read_enable_valid view Enabled)). Qed.
Print Assumptions read_enable_valid.
End MemoryWidthEnableReferenceValid.
