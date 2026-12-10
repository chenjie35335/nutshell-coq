From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCJointInvariantDraft IMFetchRequestConsumeAnchor IMFetchRequestHeadChainFields IMWaitingThreeRequestConsume IBFWaitingThenJumpConsumes IBFWait3PredictionInputCompatibility.
Module IMWait3CursorStep.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 3 ->
 exists c1 r1 q1 p1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1(J.AwaitInput(Store.acc 46564%num(A.lane_store(P.actual choices before)))).
Proof.
 move=>Init Domain Run Trace Link Capture State.
 have[V0[R0[Ordinary[Input[Mask[Reset[QueueReset QueueFlush]]]]]]]:=F.actual_capture choices initial whole before records Run Domain Capture.
 have Active:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=false by rewrite Input.
 have Ready:=IBFWaitingThenJumpConsumes.IBFWaitingThenJumpConsumes.waiting_output_fire_consumes(P.actual choices before)State Mask V0 R0.
 have[NextIdle _]:=IMWaitingThreeRequestConsume.IMWaitingThreeRequestConsume.actual_consumption choices reset_sample initial whole before after cache relay q seed records Init Domain(H.physical _ _ _ _ _ _ _ _ _ Trace)Run Link Capture State.
 have Fields:=IMFetchRequestHeadChainFields.IMFetchRequestHeadChainFields.actual_head choices reset_sample initial whole before cache relay q seed pending Init Domain Trace Active.
 destruct Fields as(e0 & t0 & i0 & r0 & Queue0 & Tag0 & Accepted & PC & NPC & Tail).
 have Consumed:=IMFetchRequestConsumeAnchor.IMFetchRequestConsumeAnchor.actual_consumption choices reset_sample initial whole before after records cache relay q seed pending Init Domain Run Trace Link Active Ready QueueReset QueueFlush.
 destruct Consumed as(e1 & t1 & i1 & r1 & c1 & relay1 & q1 & p1 & Queue1 & Tag1 & After & Chain).
 rewrite Queue0 in Queue1. injection Queue1 as Same _. subst e1.
 rewrite Tag0 in Tag1. injection Tag1 as SameId SameRequest. subst i1 r1.
 exists c1,relay1,q1,p1. split;first exact After.
 split;first exact NextIdle.
 change(M.chain_from(Store.acc 46564%num(A.lane_store(P.actual choices before)))
 (IMFetchRequestSourceList.IMFetchRequestSourceList.queued choices after q1++IMFetchRequestSourceList.IMFetchRequestSourceList.pending_sources p1)
 (IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.pc choices after)).
 by rewrite NPC.
Qed.
Theorem prediction_iff choices initial whole before records:
 S.execution choices initial whole before records ->D.domain choices initial whole ->
 F.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 3 ->
 (Store.acc 51298%num(A.lane_store(P.actual choices before))=Store.acc 46564%num(A.lane_store(P.actual choices before)) <->
 low 39(Store.acc 51286%num(A.lane_store(P.actual choices before)))=low 39(Store.acc 46564%num(A.lane_store(P.actual choices before)))).
Proof.
 move=>Run Domain Capture State.
 have[_[_[_[_[Mask _]]]]]:=F.actual_capture choices initial whole before records Run Domain Capture.
 exact(IBFWait3PredictionInputCompatibility.IBFWait3PredictionInputCompatibility.actual_iff(P.actual choices before)State Mask).
Qed.
Print Assumptions actual_step.
End IMWait3CursorStep.
