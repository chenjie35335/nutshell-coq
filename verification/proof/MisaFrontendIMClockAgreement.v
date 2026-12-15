From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require MisaActualWrite MisaReferenceClockEffects MisaReferenceActualChoice MisaIMCResetFacts MisaOldStateFeedback MisaIMCAssertionControls MisaRegisterObservation CSRResetBubbles PipelineResetCoherence MscratchPhaseControl GeneralCommitObservation ParameterizedRFTransitionCone.
Module MisaFrontendIMClockAgreement.







Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Theorem next_live_equal {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41911%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9697%num(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 43903%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(ActualRegisterLane.ActualRegisterLane.lane_store view)=None ->
 Store.acc 41911%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=Store.acc 9697%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 move=>Equal NoWrite NoChoice. case Reset:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - have DUT:=MisaActualWrite.MisaActualWrite.actual_update view Reset. rewrite NoWrite in DUT.
   have Ref:=MisaReferenceClockEffects.MisaReferenceClockEffects.actual_next view.
   rewrite(CSRResetBubbles.CSRResetBubbles.resets_equal view)Reset NoChoice in Ref.
   by rewrite DUT Ref Equal.
 - have[DUT Ref]:=MisaIMCResetFacts.MisaIMCResetFacts.reset_next_common view Reset.
   by rewrite DUT Ref.
Qed.
Theorem enabled_preceding_reset_clear choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 LoFormalVerification.LoFormalVerification.expr_true choices p1[::](LoFormalExpr.LoFormalExpr.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state current) ->
 is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
Proof.
 move=>Enabled. have[Valid _]:=MisaIMCAssertionControls.MisaIMCAssertionControls.enabled_controls current Enabled.
 case Reset:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices p0 older i0 s0 before.
 have ResetChecker:is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false.
 { rewrite CheckerReset -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal before). exact Reset. }
 have Bubble:=GeneralCommitObservation.reference_valid_two_views_reset choices p0 p1 older i0 s0 i1 s1 before current ResetChecker.
 rewrite Bubble in Valid. discriminate Valid.
Qed.
Theorem original_predicate choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 41911%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=Store.acc 9697%num(ActualRegisterLane.ActualRegisterLane.lane_store current) ->
 is_zero(Store.acc 43903%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(ActualRegisterLane.ActualRegisterLane.lane_store current)=None ->
 LoFormalVerification.LoFormalVerification.expr_true choices p1[::](LoFormalExpr.LoFormalExpr.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state current) ->
 Store.acc 8704%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=[::true].
Proof.
 move=>Equal NoWrite NoChoice Enabled.
 have Reset:=enabled_preceding_reset_clear choices p0 p1 older i0 s0 i1 s1 before current Enabled.
 have DUT:=MisaActualWrite.MisaActualWrite.actual_update before Reset. rewrite NoWrite in DUT.
 have Current:Store.acc 41911%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41911%num(ActualRegisterLane.ActualRegisterLane.lane_store before)).
 { by rewrite(MisaIMCResetFacts.MisaIMCResetFacts.adjacent_dut choices p0 p1 older i0 s0 i1 s1 before current)DUT. }
 have Delay:=MisaOldStateFeedback.MisaOldStateFeedback.adjacent_delay choices p0 p1 older i0 s0 i1 s1 before current.
 have Ref:Store.acc 9848%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9697%num(ActualRegisterLane.ActualRegisterLane.lane_store current)).
 { rewrite(MisaReferenceActualChoice.MisaReferenceActualChoice.actual_output_payload current)NoChoice.
   change(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 14662%num(ActualRegisterLane.ActualRegisterLane.lane_store current))=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9697%num(ActualRegisterLane.ActualRegisterLane.lane_store current))).
   by rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old current)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have Width:size(Store.acc 41912%num(ActualRegisterLane.ActualRegisterLane.lane_store current))= 64 by rewrite Delay ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 apply(MisaRegisterObservation.MisaRegisterObservation.aligned_delay_predicate current Width).
 by rewrite Delay Ref -Equal Current ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End MisaFrontendIMClockAgreement.
Print Assumptions MisaFrontendIMClockAgreement.next_live_equal.
Print Assumptions MisaFrontendIMClockAgreement.original_predicate.
