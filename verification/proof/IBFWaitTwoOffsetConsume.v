From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require ReferenceImmediateMuxSemantics.
From NutProof Require IBFWaitingOffsetTypes IBFIdleOddNoValid DUTIBFIdleSelection DUTIBFInputTypes DUTIBFControlFields IBFOffsetRegisterBindings ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFWaitTwoOffsetConsume.








Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (51334%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46488%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (51345%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51363%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51378%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51388%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46490%num)) (@Eref VarOrder.T (46226%num))));(@Snode VarOrder.T (51377%num) (@Emux VarOrder.T (@Eref VarOrder.T (51388%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (51292%num))));(@Snode VarOrder.T (51367%num) (@Emux VarOrder.T (@Eref VarOrder.T (51378%num)) (@Eref VarOrder.T (51377%num)) (@Eref VarOrder.T (51292%num))));(@Snode VarOrder.T (51352%num) (@Emux VarOrder.T (@Eref VarOrder.T (51363%num)) (@Eref VarOrder.T (51368%num)) (@Eref VarOrder.T (51367%num))));(@Snode VarOrder.T (51338%num) (@Emux VarOrder.T (@Eref VarOrder.T (51345%num)) (@Eref VarOrder.T (51353%num)) (@Eref VarOrder.T (51352%num))));(@Snode VarOrder.T (51291%num) (@Emux VarOrder.T (@Eref VarOrder.T (51334%num)) (@Eref VarOrder.T (51338%num)) (@Eref VarOrder.T (51292%num))))].
Definition positions:seq nat := [::9828;9829;9851;9855;9906;9908;9919;9924;9933;9942].
Definition source_at position := reference_type_position_statement (Nat.div position 128,Nat.modulo position 128).
Lemma rows : nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (Nat.div position 128,Nat.modulo position 128)) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes : all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true. Proof. reflexivity. Qed.
Definition front(old idle extra:bits):seq(VarOrder.T*(fgtyp*bits)):=
 [::(51294%num,(Fuint 2,from_nat 2 2));(51292%num,(Fuint 3,old));
 (51353%num,(Fuint 3,idle));(51368%num,(Fuint 3,extra));
 (46226%num,(Fuint 1,[::true]));(46490%num,(Fuint 1,[::true]));(46488%num,(Fuint 1,[::false]))].
Lemma certificate old idle extra:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51291%num(Fuint 3)(from_nat 3 2)(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(front old idle extra)nodes)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Lemma equations {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. apply List.Forall_forall. move=> st Member. have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate. apply(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (Nat.div p 128,Nat.modulo p 128) _ _ Same Valid). Qed.
Theorem actual_control{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 TE.vtyp 51291%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\ Store.acc 51291%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2.
Proof.
 move=>State Fire Mask.
 have Valid:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46226%num 51301%num 1 ltac:(apply(NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending 9979 46226%num 51301%num);cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have VW:size(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Valid NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[valid VWord]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ VW.
 have Ready:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46490%num 46489%num 1 ltac:(apply(NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending 15636 46490%num 46489%num);cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have RW:size(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Ready NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ready RWord]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RW.
 rewrite VWord RWord /= in Fire. destruct valid,ready;try discriminate Fire.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(front(Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51353%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51368%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { unfold front. repeat constructor.
   - exact(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view).
   - exact State.
   - exact(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto)).
   - exact(NutProof.IBFWaitingOffsetTypes.IBFWaitingOffsetTypes.actual_type view 51353%num ltac:(cbn[NutProof.IBFWaitingOffsetTypes.IBFWaitingOffsetTypes.targets List.In];tauto)).
   - exact(NutProof.IBFWaitingOffsetTypes.IBFWaitingOffsetTypes.actual_type view 51368%num ltac:(cbn[NutProof.IBFWaitingOffsetTypes.IBFWaitingOffsetTypes.targets List.In];tauto)).
   - exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact VWord.
   - exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact RWord.
   - exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact Mask. }
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(equations view)(certificate _ _ _)).
Qed.
Theorem actual_next{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51292%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 2.
Proof.
 move=>State Fire Mask Reset. have[Typ Control]:=actual_control view State Fire Mask.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51292%num 3 46572%num NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_prefix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_suffix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_split NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_reg_member NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_before NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51292%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 unfold NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset Control in Value.
 change(Some(from_nat 3 2)=Some word)in Value. have Word:=Some_inj Value.
 rewrite Next -Word. reflexivity.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 2 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3 2.
Proof.
 move=>State Fire Mask Reset.
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51292%num 3 46572%num NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame).
 exact(actual_next before State Fire Mask Reset).
Qed.
Print Assumptions actual_two_views.
End IBFWaitTwoOffsetConsume.
