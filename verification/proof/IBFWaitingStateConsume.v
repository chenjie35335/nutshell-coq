From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFWaitingStateHold IBFCarryAbsenceControl IBFIdleOddNoValid DUTIBFIdleSelection DUTIBFControlFields DUTIBFStateBindings ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFWaitingStateConsume.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_control{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)wait3:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.IBFWaitingStateHold.IBFWaitingStateHold.waiting_state wait3 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 TE.vtyp 51293%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\ Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if wait3 then 0 else 1).
Proof.
 move=>State Fire Mask.
 have Valid:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46226%num 51301%num 1 ltac:(apply(NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending 9979 46226%num 51301%num);cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have VW:size(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Valid NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[valid VWord]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ VW.
 have Ready:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46490%num 46489%num 1 ltac:(apply(NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending 15636 46490%num 46489%num);cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have RW:size(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Ready NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ready RWord]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RW.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.IBFWaitingStateHold.IBFWaitingStateHold.front wait3 valid ready(Store.acc 51355%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51370%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { unfold NutProof.IBFWaitingStateHold.IBFWaitingStateHold.front. repeat constructor.
   - exact(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view).
   - exact State.
   - exact(NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.control_type view 51355%num ltac:(cbn[NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.targets List.In];tauto)).
   - exact(NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.control_type view 51370%num ltac:(cbn[NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.targets List.In];tauto)).
   - exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact VWord.
   - exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact RWord.
   - exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact Mask. }
 have[Typ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(NutProof.IBFWaitingStateHold.IBFWaitingStateHold.equations view)(NutProof.IBFWaitingStateHold.IBFWaitingStateHold.certificate wait3 valid ready _ _).
 rewrite VWord RWord /= in Fire.
 rewrite/NutProof.IBFWaitingStateHold.IBFWaitingStateHold.next_state Fire in Value. exact(conj Typ Value).
Qed.
Theorem actual_next{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)wait3:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.IBFWaitingStateHold.IBFWaitingStateHold.waiting_state wait3 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(if wait3 then 0 else 1).
Proof.
 move=>State Fire Mask Reset. have[Typ Control]:=actual_control view wait3 State Fire Mask.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset Control in Value.
 change(Some(from_nat 2(if wait3 then 0 else 1))=Some word)in Value. have Word:=Some_inj Value.
 rewrite Next -Word. destruct wait3;reflexivity.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)wait3:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=NutProof.IBFWaitingStateHold.IBFWaitingStateHold.waiting_state wait3 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2(if wait3 then 0 else 1).
Proof.
 move=>State Fire Mask Reset.
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.IBFWaitingStateHold.IBFWaitingStateHold.state_pending_frame).
 exact(actual_next before wait3 State Fire Mask Reset).
Qed.
Print Assumptions actual_two_views.
End IBFWaitingStateConsume.
