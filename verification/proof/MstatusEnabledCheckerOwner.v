From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MisaOriginalEnable MisaOriginalEnableBindings MscratchWriteOwnerZero LoExpressionFacts ParameterizedRFTransitionCone MscratchJointEffectHistory MscratchWriteOwnerHistory EXWBCheckerTokenStep.
Module MstatusEnabledCheckerOwner.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma checker_valid_wire {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 Store.acc (8603%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 have T8603:=MisaOriginalEnable.MisaOriginalEnable.wire_type view (8603%num) ltac:(unfold MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires;left;reflexivity).
 have T8900:=MisaOriginalEnable.MisaOriginalEnable.wire_type view (8900%num) ltac:(unfold MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires;do 1 right;left;reflexivity).
 have T9772:=MisaOriginalEnable.MisaOriginalEnable.wire_type view (9772%num) ltac:(unfold MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires;do 2 right;left;reflexivity).
 have E8603:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8603%num) (8388%num) 1 ltac:(apply MisaOriginalEnableBindings.MisaOriginalEnableBindings.pending;unfold MisaOriginalEnableBindings.MisaOriginalEnableBindings.statements;cbn [List.In];tauto) T8603.
 have E8900:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8900%num) (8603%num) 1 ltac:(apply MisaOriginalEnableBindings.MisaOriginalEnableBindings.pending;unfold MisaOriginalEnableBindings.MisaOriginalEnableBindings.statements;cbn [List.In];tauto) T8900.
 have E9772:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9772%num) (8900%num) 1 ltac:(apply MisaOriginalEnableBindings.MisaOriginalEnableBindings.pending;unfold MisaOriginalEnableBindings.MisaOriginalEnableBindings.statements;cbn [List.In];tauto) T9772.
 have Width:size (Store.acc (8603%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))= 1 by rewrite E8603 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 by rewrite E9772 E8900 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
Theorem actual_enable_valid {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (LoCircuit.LoCircuit.value lo_assert_39_enable (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=false ->
 is_zero (Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false.
Proof.
 move=>Enabled.
 case Zero:(is_zero (Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));last reflexivity.
 have Z8603:is_zero (Store.acc (8603%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true by rewrite -(checker_valid_wire view).
 have T8603:=MisaOriginalEnable.MisaOriginalEnable.wire_type view (8603%num) ltac:(unfold MisaOriginalEnableBindings.MisaOriginalEnableBindings.wires;left;reflexivity).
 have Disabled:is_zero (LoCircuit.LoCircuit.value lo_assert_39_enable (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { unfold lo_assert_39_enable. rewrite !LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn [LoFirrtl.type_of_fexpr]. rewrite T8603.
   apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left.
   apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left.
   apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right. exact Z8603. }
 by rewrite Disabled in Enabled.
Qed.
Theorem enabled_checker_owner choices cycle states tokens origin events previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle cycle) previous inputs states) :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices cycle states tokens origin events ->
 is_zero (LoCircuit.LoCircuit.value lo_assert_39_enable (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=false ->
 exists id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some id.
Proof.
 move=>History Enabled. have Valid:=actual_enable_valid view Enabled.
 have [state [Root [_ [_ Slot]]]]:=MscratchWriteOwnerHistory.MscratchWriteOwnerHistory.history_validity choices cycle states tokens origin events History.
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. have Same:=Some_inj Root. subst state.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Slot. rewrite Valid /= in Slot.
 destruct (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens) as [id|] eqn:Owner.
 - exists id. reflexivity.
 - discriminate Slot.
Qed.
Print Assumptions checker_valid_wire.
Print Assumptions actual_enable_valid.
Print Assumptions enabled_checker_owner.
End MstatusEnabledCheckerOwner.
