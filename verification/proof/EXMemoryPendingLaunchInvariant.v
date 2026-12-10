From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryRequestReportCapture DUTLSUInputNoFlush EXForwardFlushEquality DUTLSExecIdleIncomplete EXMemoryPendingWaitStep DUTLSUWaitingReportHold DUTLSUResetEqualityBindings EXMemoryRetainedOrigin EXMemoryRetainedOwnerStable PipelineIncompleteNoFlush DUTLSExecIncomplete DUTLSUResponseRoute DUTLSUOuterCompletionRun DUTLSUCompletionRoute DUTLSUCompletionTokenHold.
Module EXMemoryPendingLaunchInvariant.
Theorem launch_pending_owner q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states) :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 exists id e, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e=k /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None.
Proof.
 move=> Whole Initialize Along Run History Word Request PF Reset.
 have Current:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle _ _ _ _ _ Initialize Along Current.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have[id Slot]:=DUTLSURequestOwner.DUTLSURequestOwner.idle_request_has_ex_owner view tokens Valid Idle Request.
 have FU:=DUTMemoryLegalRequestOrigin.DUTMemoryLegalRequestOrigin.idle_request_fu_one view Idle Request.
 have Input:=DUTLSURequestProperties.DUTLSURequestProperties.idle_request_input view Idle Request.
 have InputActive:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Input.
 have Flush:=DUTLSUInputNoFlush.DUTLSUInputNoFlush.active_input_no_flush choices phase previous edge_inputs states view InputActive.
 have EXFlush:is_zero(Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite -(EXForwardFlushEquality.EXForwardFlushEquality.ex_issue_flush_equal view)Flush. reflexivity. }
 have[Read Write]:=DUTLSURequestProperties.DUTLSURequestProperties.request_implies_aligned view Request.
 have Inner:=DUTLSExecIdleIncomplete.DUTLSExecIdleIncomplete.idle_no_alignment_fault_incomplete view Word Read Write.
 have Outer:=@DUTLSUOuterCompletionRun.DUTLSUOuterCompletionRun.incomplete choices inputs initial sample samples future states phase previous edge_inputs view Whole Initialize Along Run PF Read Write Inner.
 have Consume:=DUTLSUCompletionRoute.DUTLSUCompletionRoute.lsu_incomplete_disables_consume view FU Outer.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1
 ltac:(apply DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.member_pending;cbn[DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.statements List.In];tauto)
 ltac:(apply DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.wire_type;cbn[DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.wires List.In];tauto).
 have ResetWord:=is_zero_zeros Reset.
 have PipelineReset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ResetWord low_zeros. exact(zeros_is_zero 1). }
 have EX:=DUTLSUCompletionTokenHold.DUTLSUCompletionTokenHold.incomplete_keeps_same_ex_token view k tokens id Valid Slot FU Outer PipelineReset EXFlush.
 have Capture:=DUTMemoryRequestReportCapture.DUTMemoryRequestReportCapture.request_has_capture view Request.
 exists id,(EXMemoryReportJointHistory.EXMemoryReportJointHistory.Capture k(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ActualRegisterLane.ActualRegisterLane.lane_store view)(Some id)).
 split;first exact Slot. split.
 - unfold EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance. rewrite Reset Slot.
   case ReadZero:(is_zero(Store.acc 1835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Capture |- *;last reflexivity.
   case WriteZero:(is_zero(Store.acc 1852%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Capture |- *;last reflexivity. discriminate Capture.
 - split;first reflexivity. split;first reflexivity. split;first reflexivity. split;first exact EX.
   unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite Consume. cbn[is_zero]. by rewrite andbF.
Qed.
Print Assumptions launch_pending_owner.
End EXMemoryPendingLaunchInvariant.
