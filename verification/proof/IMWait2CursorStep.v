From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCJointInvariantDraft IMWaitingTwoRetainedRequest IMFetchRequestNoPopAnchor IMFetchRequestConsumeAnchor.
Module IMWait2CursorStep.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Theorem actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 M.chain_from anchor(L.queued choices before q++L.pending_sources pending)(Q.pc choices before) ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 2 ->
 exists c1 r1 q1 p1,H.history choices initial whole after c1 r1 q1 seed p1 /\
 J.cursor_realized choices after q1 p1(J.ExtraCursor anchor(from_nat 3 2)).
Proof.
 move=>Init Domain Run Trace Chain Link Capture State.
 have[V0[R0[Ordinary[Input[Mask[Reset[QueueReset QueueFlush]]]]]]]:=F.actual_capture choices initial whole before records Run Domain Capture.
 have Ready:=IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.actual_no_input_ready(P.actual choices before)State Input Mask.
 have Cancel:=IMFetchRequestConsumeAnchor.IMFetchRequestConsumeAnchor.uncanceled(P.actual choices before)QueueReset QueueFlush.
 have Retained:=IMWaitingTwoRetainedRequest.IMWaitingTwoRetainedRequest.actual_consumption choices reset_sample initial whole before after cache relay q seed records Init Domain(H.physical _ _ _ _ _ _ _ _ _ Trace)Run Link Capture State.
 destruct Retained as[NextState[NextOffset Rest]].
 have After:=IMFetchRequestNoPopAnchor.IMFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records cache relay q seed pending anchor Init Domain Run Trace Chain Link Cancel(or_intror Ready).
 destruct After as(c1 & r1 & q1 & p1 & AfterTrace & AfterChain).
 exists c1,r1,q1,p1. split;first exact AfterTrace.
 split;first exact NextState. split.
 - exact NextOffset.
 - exact AfterChain.
Qed.
Print Assumptions actual_step.
End IMWait2CursorStep.
