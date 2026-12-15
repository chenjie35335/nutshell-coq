From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFExtraTwoInverseControl IBFExtraOffsetRegisterStep IBFOffsetRegisterBindings DUTIBFStateBindings IBFRedirectStateCancellation.
Module IBFExtraTwoInverseClock.








Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem next_control:
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 1 ->
 Store.acc 51292%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 2 ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 /\Store.acc 51291%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2.
Proof.
 move=>NextState NextOffset.
 have[sw[SV SN]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in SV.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in SV. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in SV.
 cbn[LoFirrtl.type_of_fexpr]in SV.
 have ST:=NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type view 51293%num(Fuint 2)ltac:(cbn[NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto).
 rewrite ST !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in SV. cbn[Nat.max Nat.sub]in SV. rewrite ?zext0 in SV.
 case Reset:(is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in SV.
 - change(Some(Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Some sw)in SV.
   injection SV as SW. rewrite SN -SW in NextState.
   have ShapeState:size(Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51293 view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 2 _ ShapeState)in NextState.
   have[ow[OV ON]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51292%num 3 46572%num NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_prefix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_suffix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_split NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_reg_member NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_before NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_drive_after.
   rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 51292%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in OV.
   unfold NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_driver_body in OV. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in OV.
   cbn[LoFirrtl.type_of_fexpr]in OV.
   have OT:=NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type view 51291%num(Fuint 3)ltac:(cbn[NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto).
   rewrite OT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset in OV. cbn[Nat.max Nat.sub]in OV. rewrite ?zext0 in OV.
   change(Some(Store.acc 51291%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Some ow)in OV.
   injection OV as OW. rewrite ON -OW in NextOffset.
   have ShapeOffset:size(Store.acc 51291%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51291 view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ ShapeOffset)in NextOffset.
   exact(conj Reset(conj NextState NextOffset)).
 - change(Some(from_nat 2 0)=Some sw)in SV. injection SV as SW.
   rewrite SN -SW in NextState. discriminate NextState.
Qed.
Theorem nofire_predecessor:
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 1 ->
 Store.acc 51292%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 2 ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 2 1 /\
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 2.
Proof.
 move=>NoFire State Offset. have[_[ControlState ControlOffset]]:=next_control State Offset.
 split;first exact(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.nofire_extra_predecessor view NoFire ControlState).
 rewrite(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.nofire_offset view NoFire)in ControlOffset. exact ControlOffset.
Qed.
End Actual.
Theorem two_view_control choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 ->
 Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3 2 ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true /\
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 1 /\Store.acc 51291%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2.
Proof.
 move=>State Offset. apply(next_control before).
 - rewrite -(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame). exact State.
 - rewrite -(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51292%num 3 46572%num NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_prefix NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_split NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_decl_after NutProof.IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.offset_pending_frame). exact Offset.
Qed.
Print Assumptions two_view_control.
End IBFExtraTwoInverseClock.
