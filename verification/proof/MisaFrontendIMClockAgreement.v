From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require MisaActualWrite MisaReferenceClockEffects MisaReferenceActualChoice MisaResetOverwriteAnchors MisaOldStateFeedback MisaEpochOriginalAssertion MisaRegisterObservation CSRResetBubbles PipelineResetCoherence MscratchPhaseControl GeneralCommitObservation ParameterizedRFTransitionCone.
Module MisaFrontendIMClockAgreement.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Choice:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module Old:=MisaOldStateFeedback.MisaOldStateFeedback.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem next_live_equal {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 41911%num(A.lane_store view)=Store.acc 9697%num(A.lane_store view) ->
 is_zero(Store.acc 43903%num(A.lane_store view))=true ->Choice.choice_10205(A.lane_store view)=None ->
 Store.acc 41911%num(C.next_registers(V.view_state view))=Store.acc 9697%num(C.next_registers(V.view_state view)).
Proof.
 move=>Equal NoWrite NoChoice. case Reset:(is_zero(Store.acc 41544%num(A.lane_store view))).
 - have DUT:=MisaActualWrite.MisaActualWrite.actual_update view Reset. rewrite NoWrite in DUT.
   have Ref:=MisaReferenceClockEffects.MisaReferenceClockEffects.actual_next view.
   rewrite(CSRResetBubbles.CSRResetBubbles.resets_equal view)Reset NoChoice in Ref.
   by rewrite DUT Ref Equal.
 - have[DUT Ref]:=MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.reset_next_common view Reset.
   by rewrite DUT Ref.
Qed.
Theorem enabled_preceding_reset_clear choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(current:V.edge_view choices p1 s0 i1 s1):
 LoFormalVerification.LoFormalVerification.expr_true choices p1[::](F.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(V.view_state current) ->
 is_zero(Store.acc 41544%num(A.lane_store before))=true.
Proof.
 move=>Enabled. have[Valid _]:=MisaEpochOriginalAssertion.MisaEpochOriginalAssertion.enabled_controls current Enabled.
 case Reset:(is_zero(Store.acc 41544%num(A.lane_store before)));first reflexivity.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices p0 older i0 s0 before.
 have ResetChecker:is_zero(Store.acc 7922%num(A.lane_store before))=false.
 { rewrite CheckerReset -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal before). exact Reset. }
 have Bubble:=GeneralCommitObservation.reference_valid_two_views_reset choices p0 p1 older i0 s0 i1 s1 before current ResetChecker.
 rewrite Bubble in Valid. discriminate Valid.
Qed.
Theorem original_predicate choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(current:V.edge_view choices p1 s0 i1 s1):
 Store.acc 41911%num(A.lane_store current)=Store.acc 9697%num(A.lane_store current) ->
 is_zero(Store.acc 43903%num(A.lane_store before))=true ->Choice.choice_10205(A.lane_store current)=None ->
 LoFormalVerification.LoFormalVerification.expr_true choices p1[::](F.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(V.view_state current) ->
 Store.acc 8704%num(A.lane_store current)=[::true].
Proof.
 move=>Equal NoWrite NoChoice Enabled.
 have Reset:=enabled_preceding_reset_clear choices p0 p1 older i0 s0 i1 s1 before current Enabled.
 have DUT:=MisaActualWrite.MisaActualWrite.actual_update before Reset. rewrite NoWrite in DUT.
 have Current:Store.acc 41911%num(A.lane_store current)=C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before)).
 { by rewrite(MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.adjacent_dut choices p0 p1 older i0 s0 i1 s1 before current)DUT. }
 have Delay:=Old.adjacent_delay choices p0 p1 older i0 s0 i1 s1 before current.
 have Ref:Store.acc 9848%num(A.lane_store current)=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store current)).
 { rewrite(Choice.actual_output_payload current)NoChoice.
   change(C.fit(Fuint 64)(Store.acc 14662%num(A.lane_store current))=C.fit(Fuint 64)(Store.acc 9697%num(A.lane_store current))).
   by rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old current)P.fit_idempotent. }
 have Width:size(Store.acc 41912%num(A.lane_store current))= 64 by rewrite Delay P.fit_uint_low size_low.
 apply(MisaRegisterObservation.MisaRegisterObservation.aligned_delay_predicate current Width).
 by rewrite Delay Ref -Equal Current P.fit_idempotent.
Qed.
End MisaFrontendIMClockAgreement.
Print Assumptions MisaFrontendIMClockAgreement.next_live_equal.
Print Assumptions MisaFrontendIMClockAgreement.original_predicate.
