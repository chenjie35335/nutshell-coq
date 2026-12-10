From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFExtraTwoInverseControl IBFExtraOffsetRegisterStep IBFOffsetRegisterBindings DUTIBFStateBindings IBFRedirectStateCancellation.
Module IBFExtraTwoInverseClock.
Module I:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module O:=IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.
Module B:=DUTIBFStateBindings.DUTIBFStateBindings.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem next_control:
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 1 ->
 Store.acc 51292%num(C.next_registers(V.view_state view))=from_nat 3 2 ->
 is_zero(Store.acc 46571%num(A.lane_store view))=true /\
 Store.acc 51293%num(A.lane_store view)=from_nat 2 1 /\Store.acc 51291%num(A.lane_store view)=from_nat 3 2.
Proof.
 move=>NextState NextOffset.
 have[sw[SV SN]]:=A.lane_driver_value view 51294%num 2 46572%num B.state_decl_prefix B.state_decl_suffix B.state_drive_prefix B.state_drive_suffix B.state_driver_body B.state_decl_split B.state_drive_split B.state_reg_member B.state_decl_before B.state_decl_after B.state_drive_after.
 rewrite(F.invalid_free_value B.state_driver_body choices phase[::](F.ConnectionBody 51294%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in SV.
 unfold B.state_driver_body in SV. rewrite P.value_mux in SV.
 cbn[LoFirrtl.type_of_fexpr]in SV.
 have ST:=I.actual_type view 51293%num(Fuint 2)ltac:(cbn[I.fields List.In];tauto).
 rewrite ST !P.value_ref P.value_literal in SV. cbn[Nat.max Nat.sub]in SV. rewrite ?zext0 in SV.
 case Reset:(is_zero(Store.acc 46571%num(A.lane_store view)))in SV.
 - change(Some(Store.acc 51293%num(A.lane_store view))=Some sw)in SV.
   injection SV as SW. rewrite SN -SW in NextState.
   have ShapeState:size(Store.acc 51293%num(A.lane_store view))= 2 by rewrite(I.value_51293 view)P.fit_uint_low size_low.
   rewrite(P.fit_at_width 2 _ ShapeState)in NextState.
   have[ow[OV ON]]:=A.lane_driver_value view 51292%num 3 46572%num O.offset_decl_prefix O.offset_decl_suffix O.offset_drive_prefix O.offset_drive_suffix O.offset_driver_body O.offset_decl_split O.offset_drive_split O.offset_reg_member O.offset_decl_before O.offset_decl_after O.offset_drive_after.
   rewrite(F.invalid_free_value O.offset_driver_body choices phase[::](F.ConnectionBody 51292%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in OV.
   unfold O.offset_driver_body in OV. rewrite P.value_mux in OV.
   cbn[LoFirrtl.type_of_fexpr]in OV.
   have OT:=I.actual_type view 51291%num(Fuint 3)ltac:(cbn[I.fields List.In];tauto).
   rewrite OT !P.value_ref P.value_literal Reset in OV. cbn[Nat.max Nat.sub]in OV. rewrite ?zext0 in OV.
   change(Some(Store.acc 51291%num(A.lane_store view))=Some ow)in OV.
   injection OV as OW. rewrite ON -OW in NextOffset.
   have ShapeOffset:size(Store.acc 51291%num(A.lane_store view))= 3 by rewrite(I.value_51291 view)P.fit_uint_low size_low.
   rewrite(P.fit_at_width 3 _ ShapeOffset)in NextOffset.
   exact(conj Reset(conj NextState NextOffset)).
 - change(Some(from_nat 2 0)=Some sw)in SV. injection SV as SW.
   rewrite SN -SW in NextState. discriminate NextState.
Qed.
Theorem nofire_predecessor:
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 1 ->
 Store.acc 51292%num(C.next_registers(V.view_state view))=from_nat 3 2 ->
 C.fit(Fuint 2)(Store.acc 51294%num(A.lane_store view))=from_nat 2 1 /\
 C.fit(Fuint 3)(Store.acc 51292%num(A.lane_store view))=from_nat 3 2.
Proof.
 move=>NoFire State Offset. have[_[ControlState ControlOffset]]:=next_control State Offset.
 split;first exact(I.nofire_extra_predecessor view NoFire ControlState).
 rewrite(I.nofire_offset view NoFire)in ControlOffset. exact ControlOffset.
Qed.
End Actual.
Theorem two_view_control choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(A.lane_store after)=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store after)=from_nat 3 2 ->
 is_zero(Store.acc 46571%num(A.lane_store before))=true /\
 Store.acc 51293%num(A.lane_store before)=from_nat 2 1 /\Store.acc 51291%num(A.lane_store before)=from_nat 3 2.
Proof.
 move=>State Offset. apply(next_control before).
 - rewrite -(A.lane_current_carry after 51294%num 2 46572%num B.state_decl_prefix B.state_decl_suffix(V.view_state before)(V.view_root before)B.state_decl_split B.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame). exact State.
 - rewrite -(A.lane_current_carry after 51292%num 3 46572%num O.offset_decl_prefix O.offset_decl_suffix(V.view_state before)(V.view_root before)O.offset_decl_split O.offset_decl_after O.offset_pending_frame). exact Offset.
Qed.
Print Assumptions two_view_control.
End IBFExtraTwoInverseClock.
