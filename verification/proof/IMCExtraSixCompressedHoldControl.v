From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFExtraOffsetTwoAdvance IBFExtraOffsetRegisterStep IBFExtraEffectiveOffset DUTIBFInvalidInput IBFOffsetSixValidByLength IBFIdleOddNoValid DUTIBFInputTypes DUTIBFAlignedWords DUTIBFControlFields DUTIBFIdleSelection ReferenceImmediateMuxSemantics IBFOffsetRegisterBindings DUTIBFStateBindings.
Module IMCExtraSixCompressedHoldControl.
Definition frontier b0 b1 b2 b3:= [::
 (51294%num,(Fuint 2,from_nat 2 1));(51292%num,(Fuint 3,from_nat 3 6));
 (51406%num,(Fuint 3,from_nat 3 6));(51324%num,(Fuint 1,[::true]));
 (46500%num,(Fuint 4,[::b0;b1;b2;b3]));(46570%num,(Fuint 1,[::true]));
 (46226%num,(Fuint 1,[::true]));(46490%num,(Fuint 1,[::false]));(46488%num,(Fuint 1,[::false]))].
Lemma offset_certificate b0 b1 b2 b3:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51291%num(Fuint 3)(from_nat 3 6)
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier b0 b1 b2 b3)IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.nodes)=true.
Proof. destruct b0,b1,b2,b3;vm_compute;reflexivity. Qed.
Lemma state_certificate b0 b1 b2 b3:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51293%num(Fuint 2)(from_nat 2 1)
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier b0 b1 b2 b3)IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.nodes)=true.
Proof. destruct b0,b1,b2,b3;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp
 ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem actual_control {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 (lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 (TE.vtyp 51291%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\ Store.acc 51291%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 6) /\
 (TE.vtyp 51293%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\ Store.acc 51293%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1).
Proof.
 move=>Extra Six Compressed Input NoFire Mask.
 have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.effective_six view Extra Six.
 have Output:=IBFOffsetSixValidByLength.IBFOffsetSixValidByLength.actual_valid view true true Extra Effective Compressed Mask.
 rewrite Input /= in Output.
 have Branch:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46500%num 46499%num 4 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 by rewrite Branch ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have Ready:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46490%num 46489%num 1 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have RW:size(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Ready ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ready ReadyWord]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RW.
 have Stopped:Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite Output ReadyWord /= in NoFire. destruct ready;[discriminate NoFire|exact ReadyWord]. }
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 have OrdinaryType:=proj1 Eq.
 change(TE.vtyp 51324%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in OrdinaryType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier b0 b1 b2 b3).
 { unfold frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)Extra).
   constructor;first exact(conj(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))Six).
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Effective).
   constructor;first exact(conj OrdinaryType Compressed).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46500%num(Fuint 4)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Output).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Stopped).
   constructor;first exact(conj(DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Mask).
   constructor. }
 split.
 - exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::]_ _ Front(IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.equations view)(offset_certificate b0 b1 b2 b3)).
 - exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::]_ _ Front(IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.equations view)(state_certificate b0 b1 b2 b3)).
Qed.
Theorem actual_next {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 (lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51292%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 6 /\
 Store.acc 51294%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 1.
Proof.
 move=>Extra Six Compressed Input NoFire Mask Reset. have[[OffsetType Offset][StateType State]]:=actual_control view Extra Six Compressed Input NoFire Mask.
 split.
 - have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_suffix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_reg_member IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_before IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_after.
   rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51292%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
   unfold IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr]in Value. rewrite OffsetType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset Offset in Value.
   change(Some(from_nat 3 6)=Some word)in Value. have Word:=Some_inj Value.
   rewrite Next -Word. vm_compute. reflexivity.
 - have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
   rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
   unfold DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr]in Value. rewrite StateType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset State in Value.
   change(Some(from_nat 2 1)=Some word)in Value. have Word:=Some_inj Value.
   rewrite Next -Word. vm_compute. reflexivity.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 6 ->
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 (lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store before))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))=false ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 /\
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3 6.
Proof.
 move=>Extra Six Compressed Input NoFire Mask Reset. have[Offset State]:=actual_next before Extra Six Compressed Input NoFire Mask Reset.
 split.
 - rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame). exact State.
 - rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame). exact Offset.
Qed.
End IMCExtraSixCompressedHoldControl.
