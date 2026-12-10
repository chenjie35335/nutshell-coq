From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchReadyRequestConsume IMCFCaptureControlFacts IBFWaitingConsumerStep IBFWaitingThenJumpConsumes.
Module IMWaitingThreeRequestConsume.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module O:=IMFetchPhysicalRequestOrder.IMFetchPhysicalRequestOrder.
Module G:=FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.
Module Clock:=FetchQueueTaggedFIFOHandshakeClockStep.FetchQueueTaggedFIFOHandshakeClockStep.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module R:=FetchQueueRingAlgebra.FetchQueueRingAlgebra.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Theorem actual_consumption choices reset_sample initial whole before after cache relay q first records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->F.flow choices initial whole before cache relay q first ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(A.lane_store(P.actual choices before)) ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 3 ->
 Store.acc 51294%num(A.lane_store(P.actual choices after))=from_nat 2 0 /\
 exists entry rest qnext,
 O.queued choices before q=Some entry::rest /\
 F.flow choices initial whole after
 (T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay)
 (T.next_relay(P.cycle choices before)(A.lane_store(P.actual choices before))relay)qnext first /\
 O.queued choices after qnext=rest++
 (if ~~is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))
 then[::Some(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache)]else[::]).
Proof.
 move=>Init Domain Flow Execution Link Capture State.
 have[V0[R0[Ordinary[Input[Mask[Reset[ResetClear FlushClear]]]]]]]:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.actual_capture choices initial whole before records Execution Domain Capture.
 have Active:is_zero(Store.acc 46570%num(A.lane_store(P.actual choices before)))=false by rewrite Input.
 have ReadyWord:=IBFWaitingThenJumpConsumes.IBFWaitingThenJumpConsumes.waiting_output_fire_consumes(P.actual choices before)State Mask V0 R0.
 have Fire:(lsb(Store.acc 46226%num(A.lane_store(P.actual choices before)))&&lsb(Store.acc 46490%num(A.lane_store(P.actual choices before))))=true by rewrite V0 R0.
 split.
 - destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Trace].
   exact(proj1(IBFWaitingConsumerStep.IBFWaitingConsumerStep.actual_two_views choices _ _ _ _ _ _ _ v0 v1 true State Fire Mask Reset)).
 - exact(IMFetchReadyRequestConsume.IMFetchReadyRequestConsume.actual_consumption choices reset_sample initial whole before after cache relay q first records Init Domain Flow Execution Link Active ReadyWord ResetClear FlushClear).
Qed.
Print Assumptions actual_consumption.
End IMWaitingThreeRequestConsume.
