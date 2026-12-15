From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCJointInvariantDraft IMCFetchRequestConsumeAnchor IMCFetchRequestHeadChainFields IMCWaitingThreeRequestConsume IBFWaitingThenJumpConsumes IBFWait3PredictionInputCompatibility.
Module IMCWait3CursorStep.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole before cache relay q seed pending ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 3 ->
 exists c1 r1 q1 p1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole after c1 r1 q1 seed p1 /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cursor_realized choices after q1 p1(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.AwaitInput(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
Proof.
 move=>Init Domain Run Trace Link Capture State.
 have[V0[R0[Input[Mask[Reset[QueueReset QueueFlush]]]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
 have Active:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false by rewrite Input.
 have Ready:=IBFWaitingThenJumpConsumes.IBFWaitingThenJumpConsumes.waiting_output_fire_consumes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Mask V0 R0.
 have[NextIdle _]:=IMCWaitingThreeRequestConsume.IMCWaitingThreeRequestConsume.actual_consumption choices reset_sample initial whole before after cache relay q seed records Init Domain(IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.physical _ _ _ _ _ _ _ _ _ Trace)Run Link Capture State.
 have Fields:=IMCFetchRequestHeadChainFields.IMCFetchRequestHeadChainFields.actual_head choices reset_sample initial whole before cache relay q seed pending Init Domain Trace Active.
 destruct Fields as(e0 & t0 & i0 & r0 & Queue0 & Tag0 & Accepted & PC & NPC & Tail).
 have Consumed:=IMCFetchRequestConsumeAnchor.IMCFetchRequestConsumeAnchor.actual_consumption choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link Active Ready QueueReset QueueFlush.
 destruct Consumed as(e1 & t1 & i1 & r1 & c1 & relay1 & q1 & p1 & Queue1 & Tag1 & After & Chain).
 rewrite Queue0 in Queue1. injection Queue1 as Same _. subst e1.
 rewrite Tag0 in Tag1. injection Tag1 as SameId SameRequest. subst i1 r1.
 exists c1,relay1,q1,p1. split;first exact After.
 split;first exact NextIdle.
 change(FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))
 (IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices after q1++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources p1)
 (IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices after)).
 by rewrite NPC.
Qed.
Theorem prediction_iff choices initial whole before records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 3 ->
 (Store.acc 51298%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) <->
 low 39(Store.acc 51286%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=low 39(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))).
Proof.
 move=>Run Domain Capture State.
 have[_[_[_[Mask _]]]]:=IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole before records Run Capture.
 exact(IBFWait3PredictionInputCompatibility.IBFWait3PredictionInputCompatibility.actual_iff(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)State Mask).
Qed.
Print Assumptions actual_step.
End IMCWait3CursorStep.
