From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualRegisterLane EXMemoryReportExecutionAncestor FrontendIMCLegalInstructionDomain IBFExtraWaitingPCSources IBFHalfwordPCContract IBFIdleRetainedNoForcePCStep IBFWaitingPCRHold IMCCaptureControlFacts IMCFetchActivePendingHistory IMCFetchNextInputSpan IMCPCJointInvariantDraft IMCFetchRequestConsumeAnchor IMCIdleOddHeadEpoch LoadSynchronizedReceiptExecution ParameterizedRFTransitionCone.

Module IMCPCRealizedCursorCapture.
Theorem actual_pc choices reset_sample initial whole current records cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache relay q seed pending ->
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices current q pending claim ->IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->
 low 39(Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=low 39(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc claim).
Proof.
 move=>Init Domain Run Trace Cursor Capture.
 have[_[_[Input[Mask[Reset[QueueReset QueueFlush]]]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole current records Run Capture.
 have Active:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false by rewrite Input.
 destruct claim as[anchor|anchor offset|saved anchor jump|architectural raw].
 - have[State Chain]:=Cursor.
   have PC:=IMCFetchNextInputSpan.IMCFetchNextInputSpan.actual_input_pc choices reset_sample initial whole current cache relay q seed pending anchor Init Domain Trace Chain Active.
   by rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)State Mask)PC.
 - have[State[Offset Chain]]:=Cursor.
   have PC:=IMCFetchNextInputSpan.IMCFetchNextInputSpan.actual_input_pc choices reset_sample initial whole current cache relay q seed pending anchor Init Domain Trace Chain Active.
   rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)State Mask)Offset PC.
   by rewrite IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.low_three(low_low _(leqnn 3)).
 - have[State[Value Chain]]:=Cursor.
   have Waiting:IBFWaitingPCRHold.IBFWaitingPCRHold.waiting(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
   { destruct jump;[right|left];exact State. }
   have PC:=IBFWaitingPCRHold.IBFWaitingPCRHold.emission choices initial whole current current(IBFWaitingPCRHold.IBFWaitingPCRHold.here choices initial whole current)Waiting Mask.
   by rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low Value.
 - have[State[Valid[Odd Value]]]:=Cursor.
   have Clear:=IMCFetchRequestConsumeAnchor.IMCFetchRequestConsumeAnchor.uncanceled(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)QueueReset QueueFlush.
   exfalso. exact(IMCIdleOddHeadEpoch.IMCIdleOddHeadEpoch.no_capture choices initial whole current records Run Domain State Odd Clear Capture).
Qed.
End IMCPCRealizedCursorCapture.
