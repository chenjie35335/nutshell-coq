From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFWaitingStateHold IBFCarryAbsenceControl IBFIdleOddNoValid DUTIBFIdleSelection DUTIBFControlFields DUTIBFStateBindings ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFWaitingStateConsume.
Module W:=IBFWaitingStateHold.IBFWaitingStateHold.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=DUTIBFStateBindings.DUTIBFStateBindings.
Module Types:=IBFCarryAbsenceControl.IBFCarryAbsenceControl.
Module Fields:=DUTIBFControlFields.DUTIBFControlFields.
Module Shape:=IBFIdleOddNoValid.IBFIdleOddNoValid.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_control{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)wait3:
 Store.acc 51294%num(A.lane_store view)=W.waiting_state wait3 ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=true ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 TE.vtyp 51293%num(V.view_types view)=Fuint 2 /\ Store.acc 51293%num(A.lane_store view)=from_nat 2(if wait3 then 0 else 1).
Proof.
 move=>State Fire Mask.
 have Valid:=A.lane_reference_connection view 46226%num 51301%num 1 ltac:(apply(Fields.connection_pending 9979 46226%num 51301%num);cbn[Fields.connections List.In];tauto)ltac:(apply Fields.field_type;cbn[Fields.typed_fields List.In];tauto).
 have VW:size(Store.acc 46226%num(A.lane_store view))= 1 by rewrite Valid P.fit_uint_low size_low.
 have[valid VWord]:=Shape.shape_one _ VW.
 have Ready:=A.lane_reference_connection view 46490%num 46489%num 1 ltac:(apply(Fields.connection_pending 15636 46490%num 46489%num);cbn[Fields.connections List.In];tauto)ltac:(apply Fields.field_type;cbn[Fields.typed_fields List.In];tauto).
 have RW:size(Store.acc 46490%num(A.lane_store view))= 1 by rewrite Ready P.fit_uint_low size_low.
 have[ready RWord]:=Shape.shape_one _ RW.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(W.front wait3 valid ready(Store.acc 51355%num(A.lane_store view))(Store.acc 51370%num(A.lane_store view))).
 { unfold W.front. repeat constructor.
   - exact(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view).
   - exact State.
   - exact(Types.control_type view 51355%num ltac:(cbn[Types.targets List.In];tauto)).
   - exact(Types.control_type view 51370%num ltac:(cbn[Types.targets List.In];tauto)).
   - exact(Fields.field_type view 46226%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto)).
   - exact VWord.
   - exact(Fields.field_type view 46490%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto)).
   - exact RWord.
   - exact(Fields.field_type view 46488%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto)).
   - exact Mask. }
 have[Typ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(W.equations view)(W.certificate wait3 valid ready _ _).
 rewrite VWord RWord /= in Fire.
 rewrite/W.next_state Fire in Value. exact(conj Typ Value).
Qed.
Theorem actual_next{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)wait3:
 Store.acc 51294%num(A.lane_store view)=W.waiting_state wait3 ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=true ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 is_zero(Store.acc 46571%num(A.lane_store view))=true ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2(if wait3 then 0 else 1).
Proof.
 move=>State Fire Mask Reset. have[Typ Control]:=actual_control view wait3 State Fire Mask.
 have[word[Value Next]]:=A.lane_driver_value view 51294%num 2 46572%num B.state_decl_prefix B.state_decl_suffix B.state_drive_prefix B.state_drive_suffix B.state_driver_body B.state_decl_split B.state_drive_split B.state_reg_member B.state_decl_before B.state_decl_after B.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value B.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(A.lane_store view)(V.view_types view)(erefl true))in Value.
 unfold B.state_driver_body in Value. rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ !P.value_ref P.value_literal Reset Control in Value.
 change(Some(from_nat 2(if wait3 then 0 else 1))=Some word)in Value. have Word:=Some_inj Value.
 rewrite Next -Word. destruct wait3;reflexivity.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)wait3:
 Store.acc 51294%num(A.lane_store before)=W.waiting_state wait3 ->
 (lsb(Store.acc 46226%num(A.lane_store before))&&lsb(Store.acc 46490%num(A.lane_store before)))=true ->
 Store.acc 46488%num(A.lane_store before)=[::false] ->
 is_zero(Store.acc 46571%num(A.lane_store before))=true ->
 Store.acc 51294%num(A.lane_store after)=from_nat 2(if wait3 then 0 else 1).
Proof.
 move=>State Fire Mask Reset.
 rewrite(A.lane_current_carry after 51294%num 2 46572%num B.state_decl_prefix B.state_decl_suffix(V.view_state before)(V.view_root before)B.state_decl_split B.state_decl_after W.state_pending_frame).
 exact(actual_next before wait3 State Fire Mask Reset).
Qed.
Print Assumptions actual_two_views.
End IBFWaitingStateConsume.
