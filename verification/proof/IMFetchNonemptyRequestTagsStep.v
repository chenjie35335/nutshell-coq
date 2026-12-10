From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchNonemptyRequestTags IMFetchRequestDirect.
Module IMFetchNonemptyRequestTagsStep.
Module N:=IMFetchNonemptyRequestTags.IMFetchNonemptyRequestTags.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module H:=IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.
Module Physical:=FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.
Module K:=FetchRequestTagReachedPrefix.FetchRequestTagReachedPrefix.
Module Direct:=IMFetchRequestDirect.IMFetchRequestDirect.
Theorem actual_step choices reset_sample initial whole before after records cache relay q:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 N.joint choices initial whole(P.cycle choices before)(P.previous choices before)cache relay q ->
 exists head enq reset,head<4 /\
 Store.acc 47263%num(A.lane_store(P.actual choices before))=from_nat 2 head /\
 Store.acc 48096%num(A.lane_store(P.actual choices before))=[::enq] /\
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::reset] /\
 N.joint choices initial whole(P.cycle choices after)(P.previous choices after)
 (T.next_cache(P.cycle choices before)(A.lane_store(P.actual choices before))cache relay)
 (T.next_relay(P.cycle choices before)(A.lane_store(P.actual choices before))relay)
 (J.update q reset head enq(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache)).
Proof.
 move=>Initialize Domain Past Link[[History[Cache Entries]][Empty Tagged]].
 have Reached:=H.current_reached choices initial whole before records Past.
 have Select:=Direct.actual_direct choices reset_sample initial whole Initialize Domain before records Past.
 have Accepted:=Direct.actual_cache_capture_accepted choices reset_sample initial whole Initialize Domain before records Past.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels credit query output v0 v1 Actual Prefix Trace1].
 cbn[P.point_of P.cycle P.previous P.actual]in History,Reached,Select,Accepted,Empty|-*.
 have NoTagIdle:cache=None ->Store.acc 5591%num(A.lane_store v0)=zeros 3.
 { move=>NoneTag. exact(N.idle_current v0(Empty NoneTag)). }
 destruct History as[PhysicalHistory[ReachCache[ReachRelay ReachEntries]]].
 have[head[enq[reset[Bound[Head[Enq[Reset NextPhysical]]]]]]]:=Physical.actual_step choices k older i0 s0 cache relay q v0 PhysicalHistory.
 have[NextCache NextRelay]:=K.tags_advance choices initial whole k(A.lane_store v0)cache relay Reached ReachCache ReachRelay.
 have NextReachedEntries:=K.entries_advance choices initial whole k(A.lane_store v0)cache q reset head enq Reached ReachCache ReachEntries.
 exists head,enq,reset. split;first exact Bound. split;first exact Head. split;first exact Enq. split;first exact Reset.
 split.
 + split.
   * exact(conj NextPhysical(conj NextCache(conj NextRelay NextReachedEntries))).
   * split.
     -- exact(H.advance_cache k(A.lane_store v0)cache relay Cache Select Accepted).
     -- exact(H.advance_entries k(A.lane_store v0)cache q reset head enq Cache Entries).
 + split.
   * move=>NextNone. unfold T.next_cache in NextNone.
     case Hold:(is_zero(Store.acc 5630%num(A.lane_store v0)))in NextNone.
     -- exists(V.view_state v0). split;first exact(V.view_root v0).
        exact(CacheNoCaptureIdleStep.CacheNoCaptureIdleStep.idle_no_capture_next v0(NoTagIdle NextNone)Hold).
     -- unfold T.selected in NextNone. rewrite Select /= in NextNone. discriminate NextNone.
   * apply(N.entries_advance k(A.lane_store v0)cache q reset head enq Tagged);last exact Enq.
     move=>NoneTag. exact(FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue v0(NoTagIdle NoneTag)).
Qed.
Print Assumptions actual_step.
End IMFetchNonemptyRequestTagsStep.
