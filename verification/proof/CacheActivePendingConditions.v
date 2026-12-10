From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CacheFakePendingFlagLinkedCauses CacheFakeFlushRedirect CacheCPUFireEnqueue CacheFirstIdleReturnSegment CacheFakeWaitRespNoEnqueueCause.
Module CacheActivePendingConditions.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Flag:=CacheFakePendingFlagLinkedCauses.CacheFakePendingFlagLinkedCauses.
Module Facts:=CacheFakePendingFlagCauses.CacheFakePendingFlagCauses.
Module Control:=CacheFakePendingFlagControl.CacheFakePendingFlagControl.
Module R:=CacheFakeFlushRedirect.CacheFakeFlushRedirect.
Module K:=CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.
Theorem force_need_after choices initial whole before after records:
 S.execution choices initial whole before records ->P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 157%num(A.lane_store(P.actual choices before)))=true ->~K.idle choices before ->
 (is_zero(Store.acc 5587%num(A.lane_store(P.actual choices before)))=false \/is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=false) ->
 is_zero(Store.acc 5587%num(A.lane_store(P.actual choices after)))=false.
Proof.
 move=>Run Link Reset NonIdle Hot.
 have Step:=Facts.actual_step choices initial whole before records Run.
 destruct Step as[s[already[need[flush[high[valid[ready[State[Already[Need[Frontier[NextNeed NextAlready]]]]]]]]]]]].
 have FlushWord:=Facts.frontier_word(P.actual choices before)s already need flush high valid ready 140%num(Fuint 2)[::flush;high]Frontier ltac:(cbn[Control.frontier List.In];tauto).
 have Either:flush||need=true.
 { destruct Hot as[NeedHot|RedirectHot].
   - rewrite Need in NeedHot. destruct need;first by rewrite orbT. discriminate NeedHot.
   - have FlushHot:is_zero(extract 0 0(Store.acc 140%num(A.lane_store(P.actual choices before))))=false by rewrite(R.cache_flush_test(P.actual choices before)).
     rewrite FlushWord in FlushHot. destruct flush;first reflexivity. discriminate FlushHot. }
 have[Carry _]:=Flag.flags_carry choices initial whole before after Link.
 rewrite Carry NextNeed Reset /=.
 destruct s;cbn[Control.next_need Control.is_idle];try by rewrite Either.
 exfalso. apply NonIdle. exact State.
Qed.
Theorem unanswered_flags_after choices initial whole before after records:
 S.execution choices initial whole before records ->P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 5587%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 5585%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 5587%num(A.lane_store(P.actual choices after)))=true /\is_zero(Store.acc 5585%num(A.lane_store(P.actual choices after)))=true.
Proof.
 move=>Run Link Redirect NoEnqueue Need Already. split.
 - case Hot:(is_zero(Store.acc 5587%num(A.lane_store(P.actual choices after))));first reflexivity.
   have[Old|Flush]:=Flag.actual_need_cause choices initial whole before after records Run Link Hot.
   + by rewrite Need in Old.
   + by rewrite(R.cache_flush_test(P.actual choices before))Redirect in Flush.
 - case Hot:(is_zero(Store.acc 5585%num(A.lane_store(P.actual choices after))));first reflexivity.
   have[Old|[Ready Response]]:=Flag.actual_already_cause choices initial whole before after records Run Link Hot.
   + by rewrite Already in Old.
   + have Flush:=CacheCPUFireEnqueue.CacheCPUFireEnqueue.actual_suppressed_fire_flush(P.actual choices before)Ready Response NoEnqueue.
     by rewrite(R.response_flush_test(P.actual choices before))Redirect in Flush.
Qed.
Theorem unanswered_state_after choices initial whole before after records:
 S.execution choices initial whole before records ->P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 157%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 5587%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 5585%num(A.lane_store(P.actual choices before)))=true ->
 ~K.idle choices before ->~K.idle choices after.
Proof.
 move=>Run Link Reset Redirect NoEnqueue Need Already NonIdle AfterIdle.
 have Next:Store.acc 5591%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(P.actual choices before)))=zeros 3.
 { rewrite -(K.state_carry choices initial whole before after Link). exact AfterIdle. }
 have[Bad|WaitResp]:=CacheFakeActualIdleInverse.CacheFakeActualIdleInverse.actual_nonidle_next_idle choices initial whole before records Run(K.actual_guard_off choices initial whole before records Run NonIdle)Next.
 - by rewrite Reset in Bad.
 - have[Bad|[OldNeed|[OldAlready|Flush]]]:=CacheFakeWaitRespNoEnqueueCause.CacheFakeWaitRespNoEnqueueCause.actual_cause(P.actual choices before)WaitResp Next NoEnqueue.
   + by rewrite Reset in Bad.
   + by rewrite Need in OldNeed.
   + by rewrite Already in OldAlready.
   + by rewrite(R.response_flush_test(P.actual choices before))Redirect in Flush.
Qed.
Print Assumptions force_need_after.
Print Assumptions unanswered_state_after.
End CacheActivePendingConditions.
