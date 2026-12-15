From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCJointInvariantDraft IMCWaitingTwoRetainedRequest IMCFetchRequestNoPopAnchor IMCFetchRequestConsumeAnchor.
Module IMCWait2CursorStep.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices before q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices before) ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 2 ->
 exists c1 r1 q1 p1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ExtraCursor anchor(from_nat 3 2)).
Proof.
 move=>Init Domain Run Trace Chain Link Capture State.
 have[V0[R0[Input[Mask[Reset[QueueReset QueueFlush]]]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
 have Ready:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.actual_no_input_ready(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Input Mask.
 have Cancel:=IMCFetchRequestConsumeAnchor.IMCFetchRequestConsumeAnchor.uncanceled(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)QueueReset QueueFlush.
 have Retained:=IMCWaitingTwoRetainedRequest.IMCWaitingTwoRetainedRequest.actual_consumption choices reset_sample initial whole before after cache relay q seed records Init Domain(IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ Trace)Run Link Capture State.
 destruct Retained as[NextState[NextOffset Rest]].
 have After:=IMCFetchRequestNoPopAnchor.IMCFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Cancel(or_intror Ready).
 destruct After as(c1 & r1 & q1 & p1 & AfterTrace & AfterChain).
 exists c1,r1,q1,p1. split;first exact AfterTrace.
 split;first exact NextState. split.
 - exact NextOffset.
 - exact AfterChain.
Qed.
Print Assumptions actual_step.
End IMCWait2CursorStep.
