From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CacheActivePendingConditions CachePendingNoneConditions CacheFakeIdleFlushHold CacheFakeAcceptedLeavesIdle IMFetchAcceptedIdleSeed IMFetchAcceptedCacheCapture.
Module IMFetchActivePendingStep.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module H:=IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.
Module K:=CacheFirstIdleReturnSegment.CacheFirstIdleReturnSegment.
Module R:=CacheFakeFlushRedirect.CacheFakeFlushRedirect.
Module C:=CacheActivePendingConditions.CacheActivePendingConditions.
Module N:=CachePendingNoneConditions.CachePendingNoneConditions.
Definition accept(store:Store.t):bool:=(Store.acc 46593%num store==[::true])&&(Store.acc 46719%num store==[::true]).
Definition cancel(store:Store.t):bool:= ~~is_zero(Store.acc 157%num store)|| ~~is_zero(Store.acc 46584%num store).
Definition advance k store(pending:T.source):T.source:=
 if cancel store then None else if ~~is_zero(Store.acc 48096%num store)then None else if accept store then Some(k,store)else pending.
Definition good choices(current:P.point choices)(cache pending:T.source):Prop:=
 match pending with
 |None=>K.idle choices current \/is_zero(Store.acc 5587%num(A.lane_store(P.actual choices current)))=false
 |Some tag=>cache=Some tag /\~K.idle choices current /\is_zero(Store.acc 5587%num(A.lane_store(P.actual choices current)))=true /\is_zero(Store.acc 5585%num(A.lane_store(P.actual choices current)))=true
 end.
Lemma accept_true store:accept store=true <->H.accepted store.
Proof.
 rewrite/accept/H.accepted. split.
 - move/andP=>[/eqP Req /eqP Ready]. exact(conj Req Ready).
 - move=>[Req Ready]. by rewrite Req Ready !eqxx.
Qed.
Lemma accept_false store:accept store=false ->~H.accepted store.
Proof. move=>Off Accepted. have On:=proj2(accept_true store)Accepted. by rewrite Off in On. Qed.
Lemma cancel_false store:cancel store=false ->is_zero(Store.acc 157%num store)=true /\is_zero(Store.acc 46584%num store)=true.
Proof. rewrite/cancel. destruct(is_zero(Store.acc 157%num store)),(is_zero(Store.acc 46584%num store));cbn;intro E;try discriminate;split;reflexivity. Qed.
Lemma cancel_true store:cancel store=true ->is_zero(Store.acc 157%num store)=false \/is_zero(Store.acc 46584%num store)=false.
Proof. rewrite/cancel. destruct(is_zero(Store.acc 157%num store)),(is_zero(Store.acc 46584%num store));cbn;intro E;try discriminate;first[by left|by right]. Qed.
Theorem actual_preserve choices reset_sample initial whole before after records cache relay pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->good choices before cache pending ->
 good choices after(T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay)
 (advance(P.cycle choices before)(A.lane_store(P.actual choices before))pending).
Proof.
 move=>Init Domain Run Link Good. rewrite/advance.
 case Cancel:(cancel(A.lane_store(P.actual choices before))).
 - change(K.idle choices after \/is_zero(Store.acc 5587%num(A.lane_store(P.actual choices after)))=false).
   case Reset:(is_zero(Store.acc 157%num(A.lane_store(P.actual choices before))));last by left;exact(N.reset_idle_after choices initial whole before after Link Reset).
   have Redirect:is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=false.
   { destruct(cancel_true _ Cancel)as[Bad|On];last exact On. by rewrite Reset in Bad. }
   have Flush:is_zero(extract 0 0(Store.acc 140%num(A.lane_store(P.actual choices before))))=false by rewrite(R.cache_flush_test(P.actual choices before)).
   case Idle:(Store.acc 5591%num(A.lane_store(P.actual choices before))==zeros 3).
   + left. rewrite/K.idle(K.state_carry choices initial whole before after Link).
     exact(CacheFakeIdleFlushHold.CacheFakeIdleFlushHold.local_next_idle(P.actual choices before)(elimT eqP Idle)Flush).
   + right. apply(C.force_need_after choices initial whole before after records Run Link Reset);last by right.
     move=>Eq. unfold K.idle in Eq. by rewrite Eq eqxx in Idle.
 - have[Reset Redirect]:=cancel_false _ Cancel.
   case Enqueue:(is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before))));last first.
   { change(K.idle choices after \/is_zero(Store.acc 5587%num(A.lane_store(P.actual choices after)))=false).
     left. exact(FetchCacheEnqueueIdle.FetchCacheEnqueueIdle.enqueue_link_idle choices initial whole before after Link Enqueue). }
   case Accept:(accept(A.lane_store(P.actual choices before))).
   + have Accepted:=proj1(accept_true _)Accept.
     have Capture:=proj2(IMFetchAcceptedCacheCapture.IMFetchAcceptedCacheCapture.actual_capture_iff choices reset_sample initial whole before records Init Domain Run)Accepted.
     have Flush:is_zero(extract 0 0(Store.acc 140%num(A.lane_store(P.actual choices before))))=true by rewrite(R.cache_flush_test(P.actual choices before)).
     have Exit:=CacheFakeAcceptedLeavesIdle.CacheFakeAcceptedLeavesIdle.actual_capture_leaves_idle choices initial whole before records Run Capture Flush Reset.
     have[Need Already]:=IMFetchAcceptedIdleSeed.IMFetchAcceptedIdleSeed.actual_flags_after_accepted choices reset_sample initial whole before after records Init Domain Run Link Accepted.
     split;first exact(IMFetchAcceptedCacheCapture.IMFetchAcceptedCacheCapture.actual_accepted_tag choices reset_sample initial whole before records cache relay Init Domain Run Accepted).
     split.
     * move=>Idle. have Carry:=K.state_carry choices initial whole before after Link.
       destruct Exit as[One|Three].
       -- rewrite One in Carry. unfold K.idle in Idle. rewrite Carry in Idle. discriminate Idle.
       -- rewrite Three in Carry. unfold K.idle in Idle. rewrite Carry in Idle. discriminate Idle.
     * split;[by rewrite Need|by rewrite Already].
   + have Unaccepted:=accept_false _ Accept.
     have Hold:=IMFetchAcceptedCacheCapture.IMFetchAcceptedCacheCapture.actual_unaccepted_hold choices reset_sample initial whole before records cache relay Init Domain Run Unaccepted.
     destruct pending as[[id request]|].
     * destruct Good as[Cache[NonIdle[Need Already]]]. rewrite Hold.
       split;first exact Cache. split;first exact(C.unanswered_state_after choices initial whole before after records Run Link Reset Redirect Enqueue Need Already NonIdle).
       exact(C.unanswered_flags_after choices initial whole before after records Run Link Redirect Enqueue Need Already).
     * destruct Good as[Idle|Need].
       -- left. exact(N.idle_unaccepted_after choices reset_sample initial whole before after records Init Domain Run Link Idle Unaccepted).
       -- case Idle:(Store.acc 5591%num(A.lane_store(P.actual choices before))==zeros 3).
          ++ left. exact(N.idle_unaccepted_after choices reset_sample initial whole before after records Init Domain Run Link(elimT eqP Idle)Unaccepted).
          ++ right. apply(C.force_need_after choices initial whole before after records Run Link Reset);last by left.
             move=>Eq. unfold K.idle in Eq. by rewrite Eq eqxx in Idle.
Qed.
Print Assumptions actual_preserve.
End IMFetchActivePendingStep.
