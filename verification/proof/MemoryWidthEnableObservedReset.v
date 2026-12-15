From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require MemoryWidthEnableBindings ReferenceStoreValidView ReferenceLoadValidView ReferenceMemoryValidWidth MemoryQueueStateCarry ParameterizedRFTransitionCone.
From NutProof Require ActualReferenceReset ActualReferenceResetBindings.
Module MemoryWidthEnableObservedReset.




Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55382;lo_module_0_stmt_55361].
Definition positions : seq nat := [::55382;55361].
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
Theorem write_enable_reset_word {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 78) lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 Store.acc 8773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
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
 unfold LoFormalVerification.LoFormalVerification.expr_true in Enabled. fold X0TypeEnvironment.X0TypeEnvironment.canonical_types in Enabled.
 destruct Enabled as [_ Value].
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_78_enable choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 78)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) X0TypeEnvironment.X0TypeEnvironment.canonical_types Logic.eq_refl) in Value.
 unfold lo_assert_78_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[LoFirrtl.type_of_fexpr] in Value. rewrite VT RT in Value.
 change (Some(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)
 (LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)
 (LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)[::true](Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (Store.acc 8773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))[::true])=Some[::true]) in Value.
 rewrite ValidWord ResetWord in Value.
 destruct r;first exact ResetWord.
 destruct v;discriminate Value.
Qed.
Theorem read_enable_reset_word {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 81) lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 Store.acc 8780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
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
 unfold LoFormalVerification.LoFormalVerification.expr_true in Enabled. fold X0TypeEnvironment.X0TypeEnvironment.canonical_types in Enabled.
 destruct Enabled as [_ Value].
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_81_enable choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 81)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) X0TypeEnvironment.X0TypeEnvironment.canonical_types Logic.eq_refl) in Value.
 unfold lo_assert_81_enable in Value. rewrite !value_binary in Value.
 cbv beta iota zeta delta[LoFirrtl.type_of_fexpr] in Value. rewrite VT RT in Value.
 change (Some(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)
 (LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)
 (LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)[::true](Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (Store.acc 8780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))[::true])=Some[::true]) in Value.
 rewrite ValidWord ResetWord in Value.
 destruct r;first exact ResetWord.
 destruct v;discriminate Value.
Qed.
Lemma cast_reset_equal {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index sink :
 index < 2 -> nth (@Sskip VarOrder.T) statements index = @Snode VarOrder.T sink (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T 8604%num)) ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Bound Selected.
 have Member:List.In (@Snode VarOrder.T sink (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T 8604%num))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply member_pending. rewrite -Selected. exact(nth_list_member firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T) statements index Bound). }
 have[_ Cast]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Cast.
 rewrite(ActualReferenceReset.ActualReferenceReset.type_8604 view)in Cast.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8604%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Cast.
 have Wire:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8902%num 8604%num 1
 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)
 (ActualReferenceReset.ActualReferenceReset.type_8902 view).
 by rewrite Cast -Wire(ActualReferenceReset.ActualReferenceReset.reference_reset_equal view).
Qed.
Theorem write_enable_reset_clear {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 78) lo_module_0_ports lo_module_0_stmts lo_assert_78_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Enabled.
 have Pred:Store.acc 8773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by exact(write_enable_reset_word view Enabled).
 have CastMember:List.In (@Snode VarOrder.T 9118%num (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T 8604%num))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply member_pending;cbn[statements List.In];tauto. }
 have[CastType CastValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ CastMember) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in CastType,CastValue. rewrite(ActualReferenceReset.ActualReferenceReset.type_8604 view)in CastType,CastValue.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.statement_by_index 0 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite CastType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 have CastWidth:size(Store.acc 9118%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite CastValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp firrtl.LoCircuit.LoCircuit.value] in Value.
 rewrite CastWidth /= subnn zext0 in Value.
 change(Store.acc 8773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc 9118%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==[::false]])in Value.
 rewrite Pred in Value.
 have Flag:(Store.acc 9118%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==[::false])=true by congruence.
 have Zero:=elimT eqP Flag.
 by rewrite -(cast_reset_equal view 0 9118%num Logic.eq_refl Logic.eq_refl)Zero.
Qed.
Print Assumptions write_enable_reset_clear.
Theorem read_enable_reset_clear {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 LoFormalVerification.LoFormalVerification.expr_true choices phase [::](LoFormalExpr.LoFormalExpr.PropertyEnable 81) lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Enabled.
 have Pred:Store.acc 8780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by exact(read_enable_reset_word view Enabled).
 have CastMember:List.In (@Snode VarOrder.T 9134%num (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T 8604%num))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply member_pending;cbn[statements List.In];tauto. }
 have[CastType CastValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ CastMember) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in CastType,CastValue. rewrite(ActualReferenceReset.ActualReferenceReset.type_8604 view)in CastType,CastValue.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.MemoryWidthEnableBindings.MemoryWidthEnableBindings.statement_by_index 1 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite CastType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 have CastWidth:size(Store.acc 9134%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite CastValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp firrtl.LoCircuit.LoCircuit.value] in Value.
 rewrite CastWidth /= subnn zext0 in Value.
 change(Store.acc 8780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc 9134%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==[::false]])in Value.
 rewrite Pred in Value.
 have Flag:(Store.acc 9134%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==[::false])=true by congruence.
 have Zero:=elimT eqP Flag.
 by rewrite -(cast_reset_equal view 1 9134%num Logic.eq_refl Logic.eq_refl)Zero.
Qed.
Print Assumptions read_enable_reset_clear.
End MemoryWidthEnableObservedReset.
