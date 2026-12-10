From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTSretNormalDecodeBindings DUTSretNormalDecode DUTBreakLowDecode DUTQueueFunctionDecoderRoute DUTRawSourceKinds DUTImmediateOutputBindings ParameterizedRFTransitionCone ReferenceAddPathTypeMembers.
Module DUTBreakCaptureValues.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma complete0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 (TE.vtyp (50652%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\ Store.acc (50652%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 7) ->
 (TE.vtyp (50655%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\ Store.acc (50655%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 3) ->
 Store.acc (48462%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 7.
Proof.
 move=>[T50652 E50652] [T50655 E50655]. pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have N49952:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49952%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 992 Logic.eq_refl))).
 have [T49952 E49952]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49952%num) _ N49952 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49952. rewrite T50652 in T49952. change (TE.vtyp (49952%num) te=Fuint 7) in T49952.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E49952. cbn [LoFirrtl.type_of_fexpr] in E49952. rewrite T50652 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E50652 in E49952.
 have V49952:Store.acc (49952%num) store=zeros 7.
 { case:(is_zero (Store.acc (50653%num) store)) in E49952;exact E49952. }
 have N49909:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49909%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 993 Logic.eq_refl))).
 have [T49909 E49909]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49909%num) _ N49909 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49909. rewrite T50655 in T49909. change (TE.vtyp (49909%num) te=Fuint 3) in T49909.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E49909. cbn [LoFirrtl.type_of_fexpr] in E49909. rewrite T50655 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E50655 in E49909.
 have V49909:Store.acc (49909%num) store=from_nat 3 3.
 { case:(is_zero (Store.acc (50656%num) store)) in E49909;exact E49909. }
 have N49991:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49991%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 994 Logic.eq_refl))).
 have [T49991 E49991]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49991%num) _ N49991 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E49991.
 cbn [LoFirrtl.type_of_fexpr] in E49991. rewrite T49909 V49909 in E49991.
 change (Store.acc (49991%num) store=[::false]) in E49991.
 have N49992:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49992%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1000 Logic.eq_refl))).
 have [T49992 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49992%num) _ N49992 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49992. rewrite T49952 in T49992. change (TE.vtyp (49992%num) te=Fuint 7) in T49992.
 have N49995:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49995%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1001 Logic.eq_refl))).
 have [T49995 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49995%num) _ N49995 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49995. rewrite T49992 in T49995. change (TE.vtyp (49995%num) te=Fuint 7) in T49995.
 have N49993:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49993%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1002 Logic.eq_refl))).
 have [T49993 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49993%num) _ N49993 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49993. rewrite T49995 in T49993. change (TE.vtyp (49993%num) te=Fuint 7) in T49993.
 have N49990:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49990%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1003 Logic.eq_refl))).
 have [T49990 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49990%num) _ N49990 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T49990. rewrite T49993 T49992 in T49990. change (TE.vtyp (49990%num) te=Fuint 7) in T49990.
 have N49908:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49908%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 995 Logic.eq_refl))).
 have [_ E49908]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49908%num) _ N49908 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E49908. cbn [LoFirrtl.type_of_fexpr] in E49908.
 rewrite T49990 T49952 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E49991 V49952 in E49908.
 change (Store.acc (49908%num) store=zeros 7) in E49908.
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48462%num) (49908%num) 7
 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1016 right;left;reflexivity) (DUTSretNormalDecode.DUTSretNormalDecode.field_type view (48462%num) (Fuint 7) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 8 right;left;reflexivity)).
 by rewrite Output E49908.
Qed.
Lemma raw_projection0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 32 (Store.acc (3388%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=low 32 (Store.acc (48390%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3388%num) (46710%num) 64 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1008 Logic.eq_refl)) (DUTSretNormalDecode.DUTSretNormalDecode.field_type view (3388%num) (Fuint 64) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 2 right;left;reflexivity)).
 have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46710%num) (48504%num) 64 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1009 Logic.eq_refl)) (DUTSretNormalDecode.DUTSretNormalDecode.field_type view (46710%num) (Fuint 64) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 4 right;left;reflexivity)).
 have E2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48504%num) (48390%num) 64 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1010 Logic.eq_refl)) (DUTSretNormalDecode.DUTSretNormalDecode.field_type view (48504%num) (Fuint 64) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 6 right;left;reflexivity)).
 by rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low.
Qed.
Theorem actual_capture0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 32 (Store.acc (3388%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=from_N 32 1048691 ->
 Store.acc (3346%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 7 /\ Store.acc (3348%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] /\
 Store.acc (3333%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(if ~~is_zero (Store.acc (49964%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48372%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48497%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) then zeros 64 else from_N 64 1).
Proof.
 move=>Known.
 have Raw:low 32 (Store.acc (48390%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=from_N 32 1048691 by rewrite -(raw_projection0 view).
 have [Fn [Fu [Imm Kind]]]:=DUTBreakLowDecode.DUTBreakLowDecode.actual_values0 view Raw.
 have Output:=complete0 view Fn Fu.
 have Function:=DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function view false.
 change (Store.acc (3346%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (48462%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) in Function.
 have KindWire:=DUTRawSourceKinds.DUTRawSourceKinds.connection_3348 view.
 have I0:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 0 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields;cbn [iota];do 0 right;left;reflexivity).
 have I1:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 1 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields;cbn [iota];do 1 right;left;reflexivity).
 have I2:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 2 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields;cbn [iota];do 2 right;left;reflexivity).
 cbn [DUTImmediateOutputBindings.DUTImmediateOutputBindings.capture DUTImmediateOutputBindings.DUTImmediateOutputBindings.source DUTImmediateOutputBindings.DUTImmediateOutputBindings.width nth] in I0,I1,I2.
 split;first by rewrite Function Output.
 split;first by rewrite KindWire (proj2 Kind).
 rewrite I0 I1 I2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (proj2 Imm).
 case:(~~is_zero (Store.acc (49964%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48372%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48497%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity.
Qed.
Print Assumptions actual_capture0.
Lemma complete1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 (TE.vtyp (49267%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\ Store.acc (49267%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 7) ->
 (TE.vtyp (49270%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\ Store.acc (49270%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 3) ->
 Store.acc (48406%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 7.
Proof.
 move=>[T49267 E49267] [T49270 E49270]. pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have N48567:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48567%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 996 Logic.eq_refl))).
 have [T48567 E48567]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48567%num) _ N48567 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48567. rewrite T49267 in T48567. change (TE.vtyp (48567%num) te=Fuint 7) in T48567.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E48567. cbn [LoFirrtl.type_of_fexpr] in E48567. rewrite T49267 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E49267 in E48567.
 have V48567:Store.acc (48567%num) store=zeros 7.
 { case:(is_zero (Store.acc (49268%num) store)) in E48567;exact E48567. }
 have N48523:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48523%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 997 Logic.eq_refl))).
 have [T48523 E48523]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48523%num) _ N48523 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48523. rewrite T49270 in T48523. change (TE.vtyp (48523%num) te=Fuint 3) in T48523.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E48523. cbn [LoFirrtl.type_of_fexpr] in E48523. rewrite T49270 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal E49270 in E48523.
 have V48523:Store.acc (48523%num) store=from_nat 3 3.
 { case:(is_zero (Store.acc (49271%num) store)) in E48523;exact E48523. }
 have N48606:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48606%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 998 Logic.eq_refl))).
 have [T48606 E48606]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48606%num) _ N48606 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E48606.
 cbn [LoFirrtl.type_of_fexpr] in E48606. rewrite T48523 V48523 in E48606.
 change (Store.acc (48606%num) store=[::false]) in E48606.
 have N48607:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48607%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1004 Logic.eq_refl))).
 have [T48607 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48607%num) _ N48607 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48607. rewrite T48567 in T48607. change (TE.vtyp (48607%num) te=Fuint 7) in T48607.
 have N48610:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48610%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1005 Logic.eq_refl))).
 have [T48610 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48610%num) _ N48610 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48610. rewrite T48607 in T48610. change (TE.vtyp (48610%num) te=Fuint 7) in T48610.
 have N48608:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48608%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1006 Logic.eq_refl))).
 have [T48608 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48608%num) _ N48608 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48608. rewrite T48610 in T48608. change (TE.vtyp (48608%num) te=Fuint 7) in T48608.
 have N48605:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48605%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1007 Logic.eq_refl))).
 have [T48605 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48605%num) _ N48605 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T48605. rewrite T48608 T48607 in T48605. change (TE.vtyp (48605%num) te=Fuint 7) in T48605.
 have N48522:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48522%num) _ (DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending _ ltac:(exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 999 Logic.eq_refl))).
 have [_ E48522]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48522%num) _ N48522 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E48522. cbn [LoFirrtl.type_of_fexpr] in E48522.
 rewrite T48605 T48567 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E48606 V48567 in E48522.
 change (Store.acc (48522%num) store=zeros 7) in E48522.
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48406%num) (48522%num) 7
 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements;do 1017 right;left;reflexivity) (DUTSretNormalDecode.DUTSretNormalDecode.field_type view (48406%num) (Fuint 7) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 9 right;left;reflexivity)).
 by rewrite Output E48522.
Qed.
Lemma raw_projection1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 32 (Store.acc (2999%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=low 32 (Store.acc (48345%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (2999%num) (46654%num) 64 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1012 Logic.eq_refl)) (DUTSretNormalDecode.DUTSretNormalDecode.field_type view (2999%num) (Fuint 64) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 3 right;left;reflexivity)).
 have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46654%num) (48448%num) 64 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1013 Logic.eq_refl)) (DUTSretNormalDecode.DUTSretNormalDecode.field_type view (46654%num) (Fuint 64) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 5 right;left;reflexivity)).
 have E2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48448%num) (48345%num) 64 ltac:(apply DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.pending;exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.statements 1014 Logic.eq_refl)) (DUTSretNormalDecode.DUTSretNormalDecode.field_type view (48448%num) (Fuint 64) ltac:(unfold DUTSretNormalDecodeBindings.DUTSretNormalDecodeBindings.fields;do 7 right;left;reflexivity)).
 by rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low.
Qed.
Theorem actual_capture1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 32 (Store.acc (2999%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=from_N 32 1048691 ->
 Store.acc (2915%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 7 /\ Store.acc (2919%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] /\
 Store.acc (2891%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(if ~~is_zero (Store.acc (48579%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48327%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48441%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) then zeros 64 else from_N 64 1).
Proof.
 move=>Known.
 have Raw:low 32 (Store.acc (48345%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=from_N 32 1048691 by rewrite -(raw_projection1 view).
 have [Fn [Fu [Imm Kind]]]:=DUTBreakLowDecode.DUTBreakLowDecode.actual_values1 view Raw.
 have Output:=complete1 view Fn Fu.
 have Function:=DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function view true.
 change (Store.acc (2915%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (48406%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) in Function.
 have KindWire:=DUTRawSourceKinds.DUTRawSourceKinds.connection_2919 view.
 have I0:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 3 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields;cbn [iota];do 3 right;left;reflexivity).
 have I1:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 4 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields;cbn [iota];do 4 right;left;reflexivity).
 have I2:=DUTImmediateOutputBindings.DUTImmediateOutputBindings.actual_capture_input view 5 ltac:(unfold DUTImmediateOutputBindings.DUTImmediateOutputBindings.fields;cbn [iota];do 5 right;left;reflexivity).
 cbn [DUTImmediateOutputBindings.DUTImmediateOutputBindings.capture DUTImmediateOutputBindings.DUTImmediateOutputBindings.source DUTImmediateOutputBindings.DUTImmediateOutputBindings.width nth] in I0,I1,I2.
 split;first by rewrite Function Output.
 split;first by rewrite KindWire (proj2 Kind).
 rewrite I0 I1 I2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (proj2 Imm).
 case:(~~is_zero (Store.acc (48579%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48327%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48441%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity.
Qed.
Print Assumptions actual_capture1.
End DUTBreakCaptureValues.
