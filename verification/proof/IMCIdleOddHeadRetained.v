From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IBFIdleOddPacketStall IMCFetchPhysicalTagFlow FetchQueueSamePacketHold FetchQueueRetainedInputValid FetchRedirectCancellation.
Module IMCIdleOddHeadRetained.
Theorem actual_step choices initial whole before after cache relay q seed:
 IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole before cache relay q seed ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 0 ->
 lsb(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::true] ->
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 Store.acc 46316%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] ->
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false] /\
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=from_nat 2 0 /\
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=[::true] /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
Proof.
 move=>Flow Link State Parity Input Reset Flush.
 have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Flow.
 have Physical:=proj1(proj1(proj1 Joint)).
 have Good:=proj1(proj2(proj1 Physical)).
 have[QueueFlush[_ IBFFlush]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
 have Mask:Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::false]
 by rewrite IBFFlush -QueueFlush Flush.
 have Active:is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false by rewrite Input.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache0 query output v0 v1 Actual Prefix Trace].
 have[Ready Idle]:=IBFIdleOddPacketStall.IBFIdleOddPacketStall.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State Parity Input Mask.
 have InputAfter:=FetchQueueRetainedInputValid.FetchQueueRetainedInputValid.actual_two_views choices _ _ _ _ _ _ _ v0 v1(fun _=>True)(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.erase q)Good Active Ready Reset Flush.
 have PCAfter:=FetchQueueSamePacketHold.FetchQueueSamePacketHold.actual_two_views choices _ _ _ _ _ _ _ v0 v1(fun _=>True)(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.erase q)Good Active Ready Reset Flush 1(erefl true).
 exact(conj Ready(conj Idle(conj InputAfter PCAfter))).
Qed.
Print Assumptions actual_step.
End IMCIdleOddHeadRetained.
