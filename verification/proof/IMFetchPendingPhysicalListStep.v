From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchActivePendingHistory FetchResetAliases FetchRedirectCancellation IMFetchPhysicalRequestOrder.
Module IMFetchPendingPhysicalListStep.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module O:=IMFetchPhysicalRequestOrder.IMFetchPhysicalRequestOrder.
Module G:=FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.
Module Clock:=FetchQueueTaggedFIFOClockStep.FetchQueueTaggedFIFOClockStep.
Module R:=FetchQueueRingAlgebra.FetchQueueRingAlgebra.
Theorem actual_step choices initial whole before after cache relay q seed head0 enq0 reset0:
 F.flow choices initial whole before cache relay q seed ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 head0<4 ->Store.acc 47263%num(A.lane_store(P.actual choices before))=from_nat 2 head0 ->
 Store.acc 48096%num(A.lane_store(P.actual choices before))=[::enq0] ->
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::reset0] ->
 exists dequeue,
 O.queued choices after(J.update q reset0 head0 enq0(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache))=
 if C.cancel(A.lane_store(P.actual choices before))then[::]else
 (if dequeue then behead(O.queued choices before q)else O.queued choices before q)++
 (if ~~is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))then[::Some(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache)]else[::]).
Proof.
 move=>Flow Link Bound Head0 Enq0 Reset0.
 have[Joint _]:=F.facts _ _ _ _ _ _ _ _ Flow.
 have Queue:=proj1(proj1(proj1(proj1 Joint))).
 have Good:=proj1(proj2 Queue).
 have[head[tail[maybe[valid[ready[reset[flush Facts]]]]]]]:=Clock.actual_link_order choices initial whole before after(fun _=>True)q cache Link Good.
 destruct Facts as[HB[TB[HW[TW[FW[Enq[Reset[Flush[AH[AT[AF[HN[TN Order]]]]]]]]]]]]].
 have HeadSame:head0=head.
 { have Words:=Logic.eq_trans(Logic.eq_sym Head0)HW. have Numbers:=f_equal to_nat Words.
   by rewrite(@to_nat_from_nat_bounded 2 head0 Bound)(@to_nat_from_nat_bounded 2 head HB)in Numbers. }
 have EnqSame:enq0=R.enqueue head tail maybe valid by rewrite Enq0 in Enq;injection Enq.
 have ResetSame:reset0=reset by rewrite Reset0 in Reset;injection Reset.
 subst head0 enq0 reset0.
 have Current:O.queued choices before q=G.ordered head tail maybe q.
 { rewrite/O.queued HW TW FW(@to_nat_from_nat_bounded 2 head HB)(@to_nat_from_nat_bounded 2 tail TB). by destruct maybe. }
 have Cancel:C.cancel(A.lane_store(P.actual choices before))=reset||flush.
 { have ResetAlias:=FetchResetAliases.FetchResetAliases.actual_equal(P.actual choices before).
   have CacheQueue:Store.acc 157%num(A.lane_store(P.actual choices before))=Store.acc 46399%num(A.lane_store(P.actual choices before)) by exact(proj1 ResetAlias).
   have FlushAlias:=proj1(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(P.actual choices before)).
   have FlushEq:flush=~~is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before))) by rewrite Flush in FlushAlias;injection FlushAlias.
   rewrite/C.cancel CacheQueue Reset FlushEq. by destruct reset. }
 exists(R.dequeue head tail maybe ready).
 rewrite/O.queued Order -Current Cancel Enq.
 destruct(reset||flush);first reflexivity.
 by destruct(R.enqueue head tail maybe valid).
Qed.
Print Assumptions actual_step.
End IMFetchPendingPhysicalListStep.
