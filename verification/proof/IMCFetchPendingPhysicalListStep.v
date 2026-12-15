From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchActivePendingHistory FetchResetAliases FetchRedirectCancellation IMCFetchPhysicalRequestOrder.
Module IMCFetchPendingPhysicalListStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_step choices initial whole before after cache relay q seed head0 enq0 reset0:
 IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole before cache relay q seed ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 head0<4 ->Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 head0 ->
 Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::enq0] ->
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::reset0] ->
 exists dequeue,
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices after(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset0 head0 enq0(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache))=
 if IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))then[::]else
 (if dequeue then behead(IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices before q)else IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices before q)++
 (if ~~is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))then[::Some(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache)]else[::]).
Proof.
 move=>Flow Link Bound Head0 Enq0 Reset0.
 have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Flow.
 have Queue:=proj1(proj1(proj1(proj1 Joint))).
 have Good:=proj1(proj2 Queue).
 have[head[tail[maybe[valid[ready[reset[flush Facts]]]]]]]:=FetchQueueTaggedFIFOClockStep.FetchQueueTaggedFIFOClockStep.actual_link_order choices initial whole before after(fun _=>True)q cache Link Good.
 destruct Facts as[HB[TB[HW[TW[FW[Enq[Reset[Flush[AH[AT[AF[HN[TN Order]]]]]]]]]]]]].
 have HeadSame:head0=head.
 { have Words:=Logic.eq_trans(Logic.eq_sym Head0)HW. have Numbers:=f_equal to_nat Words.
   by rewrite(@to_nat_from_nat_bounded 2 head0 Bound)(@to_nat_from_nat_bounded 2 head HB)in Numbers. }
 have EnqSame:enq0=FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid by rewrite Enq0 in Enq;injection Enq.
 have ResetSame:reset0=reset by rewrite Reset0 in Reset;injection Reset.
 subst head0 enq0 reset0.
 have Current:IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices before q=FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.ordered head tail maybe q.
 { rewrite/IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued HW TW FW(@to_nat_from_nat_bounded 2 head HB)(@to_nat_from_nat_bounded 2 tail TB). by destruct maybe. }
 have Cancel:IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=reset||flush.
 { have ResetAlias:=FetchResetAliases.FetchResetAliases.actual_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   have CacheQueue:Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) by exact(proj1 ResetAlias).
   have FlushAlias:=proj1(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
   have FlushEq:flush=~~is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) by rewrite Flush in FlushAlias;injection FlushAlias.
   rewrite/IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel CacheQueue Reset FlushEq. by destruct reset. }
 exists(FetchQueueRingAlgebra.FetchQueueRingAlgebra.dequeue head tail maybe ready).
 rewrite/IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued Order -Current Cancel Enq.
 destruct(reset||flush);first reflexivity.
 by destruct(FetchQueueRingAlgebra.FetchQueueRingAlgebra.enqueue head tail maybe valid).
Qed.
End IMCFetchPendingPhysicalListStep.
