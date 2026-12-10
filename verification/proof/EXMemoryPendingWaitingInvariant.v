From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingWaitStep DUTLSUWaitingReportHold DUTLSUResetEqualityBindings EXMemoryRetainedOrigin EXMemoryRetainedOwnerStable PipelineIncompleteNoFlush DUTLSExecIncomplete DUTLSUResponseRoute DUTLSUOuterCompletionRun DUTLSUCompletionRoute DUTLSUCompletionTokenHold.
Module EXMemoryPendingWaitingInvariant.
Theorem waiting_pending_survives q choices inputs initial sample samples future k states tokens stores entry labels cache query output before_phase older before_inputs previous phase edge_inputs
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices before_phase older before_inputs previous)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)e id mode :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 List.In mode [::1;2] ->Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 mode ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None.
Proof.
 move=> Whole Initialize Along Run History Entry Captured Slot PreviousIncomplete Mode Word PF Response Reset.
 have FullMode:List.In mode [::0;1;2] by right.
 have[Consume[Outer[EX WB]]]:=EXMemoryPendingWaitStep.EXMemoryPendingWaitStep.wait_owner_step q choices inputs initial sample samples future k states tokens stores entry labels cache query output before_phase older before_inputs previous phase edge_inputs before view e id mode Whole Initialize Along Run History Entry Captured Slot PreviousIncomplete FullMode Word PF Response.
 have NonIdle:is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by destruct Mode as[Mode|[Mode|[]]];subst mode;rewrite Word.
 have Carry:=DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_capture_hold view k tokens entry NonIdle.
 rewrite Reset Entry in Carry. split;first (rewrite Entry;exact Carry).
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1
 ltac:(apply DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.member_pending;cbn[DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.statements List.In];tauto)
 ltac:(apply DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.wire_type;cbn[DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.wires List.In];tauto).
 have ResetWord:=is_zero_zeros Reset.
 have PipelineReset:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ResetWord low_zeros. exact(zeros_is_zero 1). }
 rewrite PipelineReset in EX. split;assumption.
Qed.
Print Assumptions waiting_pending_survives.
End EXMemoryPendingWaitingInvariant.
