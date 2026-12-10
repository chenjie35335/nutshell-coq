From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXWBCheckerTokenStep MDUMultiplierRequestGhost MDUMultiplierRequestValidity MDUMultiplierProtocolInvariant MDUMultiplierRecordedControl MDUResetRefillNoRequest MDUMultiplierPendingOwnerStep MDUMultiplierOutputSelection MDUMultiplierRegister44891 MDUMultiplierRegister44890 MDUMultiplierRegister44892 MDURequestControl MDULaunchOwner MDULaunchNoFlush MDUMultiplierOutputOrigin.
Module MDUMultiplierReceiptPrefixViews.
Theorem same_owner_1 choices k older i0 s0 i1 s1 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0) (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=false ->
 exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)=Some owner.
Proof.
 move=>History E1 Accepted CurrentActive.
 have H1:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 History E1.
 have R0:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true.
 { case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));first reflexivity.
   have Off:=MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_1_no_request choices k older i0 s0 i1 s1 tokens stores v0 v1 History E1 Reset.
   rewrite CurrentActive in Off. discriminate Off. }
 have RequestActive:=MDUMultiplierOutputOrigin.MDUMultiplierOutputOrigin.accepted_input_active v0 Accepted.
 have[owner[Slot FU0]]:=MDULaunchOwner.MDULaunchOwner.actual_request_owner choices k s0 tokens stores older i0 v0 History RequestActive.
 have Live0:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices k s0 tokens stores older i0 owner v0 History Slot.
 have Div0:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.accepted_is_mul v0 Accepted.
 have[_[Flush0 _]]:=MDULaunchNoFlush.MDULaunchNoFlush.active_request_no_flush v0 RequestActive.
 have[_ Out0]:=MDUMultiplierProtocolInvariant.MDUMultiplierProtocolInvariant.actual_accepted_no_old_output choices k s0 tokens stores older i0 v0 History Accepted.
 have[Slot1[FU1[Live1[Div1 Flush1]]]]:=MDUMultiplierPendingOwnerStep.MDUMultiplierPendingOwnerStep.actual_step choices k older i0 s0 i1 s1 tokens stores owner v0 v1 History E1 Slot FU0 Live0 Div0 Flush0 R0 Out0.
 exists owner. exact(conj Slot Slot1).
Qed.
Print Assumptions same_owner_1.
Theorem same_owner_2 choices k older i0 s0 i1 s1 i2 s2 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0) (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1) (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v2))=false ->
 exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens))=Some owner.
Proof.
 move=>History E1 E2 Accepted CurrentActive.
 have H1:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 History E1.
 have H2:=EXFunctionHistory.EXFunctionHistory.origin_next choices k.+1 s0 i1 s1 i2 s2 _ _ v1 v2 H1 E2.
 have R0:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true.
 { case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));first reflexivity.
   have Off:=MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_2_no_request choices k older i0 s0 i1 s1 i2 s2 tokens stores v0 v1 v2 History E1 E2 Reset.
   rewrite CurrentActive in Off. discriminate Off. }
 have R1:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true.
 { case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)));first reflexivity.
   have Off:=MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_1_no_request choices k.+1 s0 i1 s1 i2 s2 _ _ v1 v2 H1 E2 Reset.
   rewrite CurrentActive in Off. discriminate Off. }
 have[pipe Ghost]:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.from_origin choices k s0 tokens stores History.
 have[A0[A1[A2 A3]]]:=MDUMultiplierProtocolInvariant.MDUMultiplierProtocolInvariant.accepted_starts_empty choices k s0 tokens stores pipe older i0 v0 Ghost Accepted.
 have[Q0[Q1[Q2 Q3]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_valid choices k s0 tokens stores pipe Ghost _(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
 rewrite A0 in Q0. rewrite A1 in Q1. rewrite A2 in Q2.
 have Mul1:Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false].
 { by rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output v1)(MDUMultiplierRegister44891.MDUMultiplierRegister44891.actual_current choices _ _ _ _ _ _ _ v0 v1)Q2. }
 have RequestActive:=MDUMultiplierOutputOrigin.MDUMultiplierOutputOrigin.accepted_input_active v0 Accepted.
 have[owner[Slot FU0]]:=MDULaunchOwner.MDULaunchOwner.actual_request_owner choices k s0 tokens stores older i0 v0 History RequestActive.
 have Live0:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices k s0 tokens stores older i0 owner v0 History Slot.
 have Div0:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.accepted_is_mul v0 Accepted.
 have[_[Flush0 _]]:=MDULaunchNoFlush.MDULaunchNoFlush.active_request_no_flush v0 RequestActive.
 have[_ Out0]:=MDUMultiplierProtocolInvariant.MDUMultiplierProtocolInvariant.actual_accepted_no_old_output choices k s0 tokens stores older i0 v0 History Accepted.
 have[Slot1[FU1[Live1[Div1 Flush1]]]]:=MDUMultiplierPendingOwnerStep.MDUMultiplierPendingOwnerStep.actual_step choices k older i0 s0 i1 s1 tokens stores owner v0 v1 History E1 Slot FU0 Live0 Div0 Flush0 R0 Out0.
 have Out1:Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false].
 { by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.consecutive_output_selected choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Div0 Div1)Mul1. }
 have[Slot2[FU2[Live2[Div2 Flush2]]]]:=MDUMultiplierPendingOwnerStep.MDUMultiplierPendingOwnerStep.actual_step choices k.+1 s0 i1 s1 i2 s2 _ _ owner v1 v2 H1 E2 Slot1 FU1 Live1 Div1 Flush1 R1 Out1.
 exists owner. exact(conj Slot Slot2).
Qed.
Print Assumptions same_owner_2.
Theorem same_owner_3 choices k older i0 s0 i1 s1 i2 s2 i3 s3 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0) (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1) (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2) (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)s2 i3 s3):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+3)1[::lo_module_0]0%num[::]s2 i3 false=Some s3 ->
 is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store v3))=false ->
 exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+2(ActualRegisterLane.ActualRegisterLane.lane_store v2)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)))=Some owner.
Proof.
 move=>History E1 E2 E3 Accepted CurrentActive.
 have H1:=EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 History E1.
 have H2:=EXFunctionHistory.EXFunctionHistory.origin_next choices k.+1 s0 i1 s1 i2 s2 _ _ v1 v2 H1 E2.
 have H3:=EXFunctionHistory.EXFunctionHistory.origin_next choices k.+2 s1 i2 s2 i3 s3 _ _ v2 v3 H2 E3.
 have R0:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=true.
 { case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)));first reflexivity.
   have Off:=MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_3_no_request choices k older i0 s0 i1 s1 i2 s2 i3 s3 tokens stores v0 v1 v2 v3 History E1 E2 E3 Reset.
   rewrite CurrentActive in Off. discriminate Off. }
 have R1:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))=true.
 { case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)));first reflexivity.
   have Off:=MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_2_no_request choices k.+1 s0 i1 s1 i2 s2 i3 s3 _ _ v1 v2 v3 H1 E2 E3 Reset.
   rewrite CurrentActive in Off. discriminate Off. }
 have R2:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v2))=true.
 { case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)));first reflexivity.
   have Off:=MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_1_no_request choices k.+2 s1 i2 s2 i3 s3 _ _ v2 v3 H2 E3 Reset.
   rewrite CurrentActive in Off. discriminate Off. }
 have[pipe Ghost]:=MDUMultiplierRequestGhost.MDUMultiplierRequestGhost.from_origin choices k s0 tokens stores History.
 have[A0[A1[A2 A3]]]:=MDUMultiplierProtocolInvariant.MDUMultiplierProtocolInvariant.accepted_starts_empty choices k s0 tokens stores pipe older i0 v0 Ghost Accepted.
 have[Q0[Q1[Q2 Q3]]]:=MDUMultiplierRequestValidity.MDUMultiplierRequestValidity.history_valid choices k s0 tokens stores pipe Ghost _(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
 rewrite A0 in Q0. rewrite A1 in Q1. rewrite A2 in Q2.
 have Mul1:Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false].
 { by rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output v1)(MDUMultiplierRegister44891.MDUMultiplierRegister44891.actual_current choices _ _ _ _ _ _ _ v0 v1)Q2. }
 have Mul2:Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=[::false].
 { by rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output v2)(MDUMultiplierRegister44891.MDUMultiplierRegister44891.actual_current choices _ _ _ _ _ _ _ v1 v2)(MDUMultiplierRegister44890.MDUMultiplierRegister44890.actual_current choices _ _ _ _ _ _ _ v0 v1)Q1. }
 have RequestActive:=MDUMultiplierOutputOrigin.MDUMultiplierOutputOrigin.accepted_input_active v0 Accepted.
 have[owner[Slot FU0]]:=MDULaunchOwner.MDULaunchOwner.actual_request_owner choices k s0 tokens stores older i0 v0 History RequestActive.
 have Live0:=MDUMultiplierRecordedControl.MDUMultiplierRecordedControl.slot_live choices k s0 tokens stores older i0 owner v0 History Slot.
 have Div0:=MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.accepted_is_mul v0 Accepted.
 have[_[Flush0 _]]:=MDULaunchNoFlush.MDULaunchNoFlush.active_request_no_flush v0 RequestActive.
 have[_ Out0]:=MDUMultiplierProtocolInvariant.MDUMultiplierProtocolInvariant.actual_accepted_no_old_output choices k s0 tokens stores older i0 v0 History Accepted.
 have[Slot1[FU1[Live1[Div1 Flush1]]]]:=MDUMultiplierPendingOwnerStep.MDUMultiplierPendingOwnerStep.actual_step choices k older i0 s0 i1 s1 tokens stores owner v0 v1 History E1 Slot FU0 Live0 Div0 Flush0 R0 Out0.
 have Out1:Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false].
 { by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.consecutive_output_selected choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Div0 Div1)Mul1. }
 have[Slot2[FU2[Live2[Div2 Flush2]]]]:=MDUMultiplierPendingOwnerStep.MDUMultiplierPendingOwnerStep.actual_step choices k.+1 s0 i1 s1 i2 s2 _ _ owner v1 v2 H1 E2 Slot1 FU1 Live1 Div1 Flush1 R1 Out1.
 have Out2:Store.acc 41740%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=[::false].
 { by rewrite(MDUMultiplierOutputSelection.MDUMultiplierOutputSelection.consecutive_output_selected choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)s0 i1 s1 i2 s2 v1 v2 Div1 Div2)Mul2. }
 have[Slot3[FU3[Live3[Div3 Flush3]]]]:=MDUMultiplierPendingOwnerStep.MDUMultiplierPendingOwnerStep.actual_step choices k.+2 s1 i2 s2 i3 s3 _ _ owner v2 v3 H2 E3 Slot2 FU2 Live2 Div2 Flush2 R2 Out2.
 exists owner. exact(conj Slot Slot3).
Qed.
Print Assumptions same_owner_3.
End MDUMultiplierReceiptPrefixViews.
