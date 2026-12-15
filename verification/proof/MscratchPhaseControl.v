From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MscratchPhaseBindings MscratchWriteOwnerSignal MscratchWriteOwnerBindings MscratchWriteOwnerZero MscratchWriteFuCode EXValidFields EXValidBindings LoExpressionFacts.
Module MscratchPhaseControl.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply MscratchPhaseBindings.MscratchPhaseBindings.member_pending;
 cbn [MscratchPhaseBindings.MscratchPhaseBindings.statements List.In]; tauto.
Ltac owner_member := apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;
 cbn [MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In]; tauto.
Ltac wire_type := apply MscratchPhaseBindings.MscratchPhaseBindings.wire_type;
 cbn [MscratchPhaseBindings.MscratchPhaseBindings.wires List.In]; tauto.
Lemma csr_reset_equal {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (41544%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=Store.acc (1297%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41544%num) (8010%num) 1 ltac:(member) ltac:(wire_type).
 have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8010%num) (1297%num) 1 ltac:(member) ltac:(wire_type).
 have E2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (1297%num) (2%num) 1 ltac:(member) ltac:(wire_type).
 by rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma csr_flush_equal_and_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7951%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=Store.acc (8320%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) /\
 size (Store.acc (7951%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 1.
Proof.
 have [_ E0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (7950%num) _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (7950%num) (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (1072%num))) ltac:(member)) Logic.eq_refl.
 have [_ E1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (8320%num) _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8320%num) (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (1072%num))) ltac:(member)) Logic.eq_refl.
 change (Store.acc (7950%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 1 1 (Store.acc (1072%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in E0.
 change (Store.acc (8320%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 1 1 (Store.acc (1072%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in E1.
 have E2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7951%num) (7950%num) 1 ltac:(member) ltac:(wire_type).
 split.
 - by rewrite E2 E0 E1 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - by rewrite E2 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma write_input_active {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero (Store.acc (41788%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false.
Proof.
 move=> Active.
 have L43804:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43834%num) (43804%num) (43839%num) ltac:(owner_member)) Active.
 have L43314:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43804%num) (43314%num) (44026%num) ltac:(owner_member)) L43804.
 have L44040:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43314%num) (44040%num) (44039%num) ltac:(owner_member)) L43314.
 have L44042:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (44040%num) (44042%num) (44041%num) ltac:(owner_member)) L44040.
 have L41543:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (44042%num) (41543%num) (44045%num) ltac:(owner_member)) L44042.
 have L41542:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view (41543%num) (41542%num) ltac:(owner_member)) L41543.
 have L41788:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view (41542%num) (41788%num) ltac:(owner_member)) L41542.
 exact L41788.
Qed.
Theorem write_disables_flush {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero (Store.acc (8320%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
Proof.
 move=> Active. have InputActive:=write_input_active view Active.
 have [T41814 _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41814%num)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [::true;true])) ltac:(owner_member).
 change (TE.vtyp (41814%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41814.
 have T8009:=EXValidFields.EXValidFields.control_type view (8009%num) 1 ltac:(cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto).
 have [T41813 _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41813%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41814%num)) (@Eref VarOrder.T (8009%num))) ltac:(owner_member).
 cbn [LoFirrtl.type_of_fexpr] in T41813. rewrite T41814 T8009 in T41813.
 change (TE.vtyp (41813%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41813.
 have [T41812 _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41812%num)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member).
 change (TE.vtyp (41812%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41812.
 have [_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41788%num) _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41788%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41813%num)) (@Eref VarOrder.T (41812%num))) ltac:(owner_member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Gate.
 cbn [LoFirrtl.type_of_fexpr] in Gate. rewrite T41813 T41812 in Gate.
 have ZeroImplies:is_zero (Store.acc (41812%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 is_zero (Store.acc (41788%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
 { move=> Zero. rewrite Gate. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
   exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Zero). }
 have CompareActive:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _ ZeroImplies InputActive.
 have [Flush Width]:=csr_flush_equal_and_width view.
 have T7951:TE.vtyp (7951%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by wire_type.
 have [_ Compare]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41812%num) _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41812%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Compare.
 cbn [LoFirrtl.type_of_fexpr] in Compare. rewrite T7951 in Compare.
 rewrite <-Flush.
 destruct (Store.acc (7951%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) as [|bit [|other rest]] eqn:Word; cbn in Width; try discriminate.
 destruct bit; last reflexivity.
 rewrite ?Word in Compare. rewrite Compare in CompareActive. discriminate CompareActive.
Qed.
Print Assumptions csr_reset_equal.
Print Assumptions write_disables_flush.
End MscratchPhaseControl.
