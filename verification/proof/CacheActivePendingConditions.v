From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CacheFakePendingFlagLinkedCauses CacheFakeFlushRedirect CacheCPUFireEnqueue CacheFirstIdleReturnSegment CacheFakeWaitRespNoEnqueueCause.
Module CacheActivePendingConditions.








Theorem force_need_after choices initial whole before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->~CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.idle choices before ->
 (is_zero(Store.acc 5587%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false \/is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false) ->
 is_zero(Store.acc 5587%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false.
Proof.
 move=>Run Link Reset NonIdle Hot.
 have Step:=CacheFakePendingFlagCauses.CacheFakePendingFlagCauses.actual_step choices initial whole before records Run.
 destruct Step as[s[already[need[flush[high[valid[ready[State[Already[Need[Frontier[NextNeed NextAlready]]]]]]]]]]]].
 have FlushWord:=CacheFakePendingFlagCauses.CacheFakePendingFlagCauses.frontier_word(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)s already need flush high valid ready 140%num(Fuint 2)[::flush;high]Frontier ltac:(cbn[CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier List.In];tauto).
 have Either:flush||need=true.
 { destruct Hot as[NeedHot|RedirectHot].
   - rewrite Need in NeedHot. destruct need;first by rewrite orbT. discriminate NeedHot.
   - have FlushHot:is_zero(extract 0 0(Store.acc 140%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))=false by rewrite(CacheFakeFlushRedirect.CacheFakeFlushRedirect.cache_flush_test(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
     rewrite FlushWord in FlushHot. destruct flush;first reflexivity. discriminate FlushHot. }
 have[Carry _]:=CacheFakePendingFlagLinkedCauses.CacheFakePendingFlagLinkedCauses.flags_carry choices initial whole before after Link.
 rewrite Carry NextNeed Reset /=.
 destruct s;cbn[CacheFakePendingFlagControl.CacheFakePendingFlagControl.next_need CacheFakePendingFlagControl.CacheFakePendingFlagControl.is_idle];try by rewrite Either.
 exfalso. apply NonIdle. exact State.
Qed.
Theorem unanswered_flags_after choices initial whole before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 5587%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 5585%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 5587%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true /\is_zero(Store.acc 5585%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true.
Proof.
 move=>Run Link Redirect NoEnqueue Need Already. split.
 - case Hot:(is_zero(Store.acc 5587%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))));first reflexivity.
   have[Old|Flush]:=CacheFakePendingFlagLinkedCauses.CacheFakePendingFlagLinkedCauses.actual_need_cause choices initial whole before after records Run Link Hot.
   + by rewrite Need in Old.
   + by rewrite(CacheFakeFlushRedirect.CacheFakeFlushRedirect.cache_flush_test(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))Redirect in Flush.
 - case Hot:(is_zero(Store.acc 5585%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))));first reflexivity.
   have[Old|[Ready Response]]:=CacheFakePendingFlagLinkedCauses.CacheFakePendingFlagLinkedCauses.actual_already_cause choices initial whole before after records Run Link Hot.
   + by rewrite Already in Old.
   + have Flush:=CacheCPUFireEnqueue.CacheCPUFireEnqueue.actual_suppressed_fire_flush(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Ready Response NoEnqueue.
     by rewrite(CacheFakeFlushRedirect.CacheFakeFlushRedirect.response_flush_test(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))Redirect in Flush.
Qed.
Theorem unanswered_state_after choices initial whole before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 5587%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 5585%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 ~CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.idle choices before ->~CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.idle choices after.
Proof.
 move=>Run Link Reset Redirect NoEnqueue Need Already NonIdle AfterIdle.
 have Next:Store.acc 5591%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=zeros 3.
 { rewrite -(CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.state_carry choices initial whole before after Link). exact AfterIdle. }
 have[Bad|WaitResp]:=CacheFakeActualIdleInverse.CacheFakeActualIdleInverse.actual_nonidle_next_idle choices initial whole before records Run(CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.actual_guard_off choices initial whole before records Run NonIdle)Next.
 - by rewrite Reset in Bad.
 - have[Bad|[OldNeed|[OldAlready|Flush]]]:=CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.actual_cause(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)WaitResp Next NoEnqueue.
   + by rewrite Reset in Bad.
   + by rewrite Need in OldNeed.
   + by rewrite Already in OldAlready.
   + by rewrite(CacheFakeFlushRedirect.CacheFakeFlushRedirect.response_flush_test(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))Redirect in Flush.
Qed.
Print Assumptions force_need_after.
Print Assumptions unanswered_state_after.
End CacheActivePendingConditions.
