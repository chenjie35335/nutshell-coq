From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFExtraNoFireClassification IBFExtraNoFireReady IBFExtraTwoNoFireReady DUTIBFStateBindings IBFCarryPCBindings IBFExtraOffsetRegisterStep.
Module IBFExtraNoFireActualStep.














Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma next_offset{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51292%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>NoFire Reset. have Control:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.nofire_offset view NoFire.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_suffix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_reg_member IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_before IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51292%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 unfold IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body in Value. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type view 51291%num(Fuint 3)ltac:(cbn[IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 change(Some(Store.acc 51291%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 injection Value as Same. by rewrite Next -Same Control ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 1 ->
 (lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store before))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))=false ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 (Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 /\
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
 (Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] \/Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false])) \/
 (exists wait3,Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2(if wait3 then 3 else 2) /\
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store before)=true /\
 Store.acc 51288%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store before))).
Proof.
 move=>State NoFire Mask Reset.
 have StateCarry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51294%num 2 46572%num DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame.
 have OffsetCarry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51292%num 3 46572%num IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame.
 have PCRCarry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51288%num 39 46572%num IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame.
 have Rule:=IBFExtraNoFireClassification.IBFExtraNoFireClassification.actual_next before State NoFire Mask. rewrite Reset /IBFExtraNoFireClassification.IBFExtraNoFireClassification.candidate in Rule.
 have Cases:Store.acc 51294%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=from_nat 2 1 \/
 Store.acc 51294%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=from_nat 2 2 \/
 Store.acc 51294%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=from_nat 2 3.
 { rewrite Rule. case:(is_zero(Store.acc 51391%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));case:(is_zero(Store.acc 51397%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));tauto. }
 destruct Cases as[Hold|[Wait2|Wait3]].
 - left. split;first by rewrite StateCarry Hold. split;first by rewrite OffsetCarry(next_offset before NoFire Reset).
   have[input Input]:=IBFExtraTwoNoFireReady.IBFExtraTwoNoFireReady.one_connection before 46570%num 46569%num 15596 ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
   destruct input;last by left. right. exact(IBFExtraNoFireReady.IBFExtraNoFireReady.actual_ready before State NoFire Mask Input Reset Hold).
 - right. exists false. have[_[Overwrite Saved]]:=IBFExtraNoFireClassification.IBFExtraNoFireClassification.waiting_pcr before false State NoFire Mask Wait2.
   split;first by rewrite StateCarry Wait2. split;first exact Overwrite. by rewrite PCRCarry Saved.
 - right. exists true. have[_[Overwrite Saved]]:=IBFExtraNoFireClassification.IBFExtraNoFireClassification.waiting_pcr before true State NoFire Mask Wait3.
   split;first by rewrite StateCarry Wait3. split;first exact Overwrite. by rewrite PCRCarry Saved.
Qed.
Print Assumptions actual_two_views.
End IBFExtraNoFireActualStep.
