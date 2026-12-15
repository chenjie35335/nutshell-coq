From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchNonemptyRequestTags IMCFetchRequestDirect.
Module IMCFetchNonemptyRequestTagsStep.
Theorem actual_step choices reset_sample initial whole before after records cache relay q:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 IMCFetchNonemptyRequestTags.IMCFetchNonemptyRequestTags.joint choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)cache relay q ->
 exists head enq reset,head<4 /\
 Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 head /\
 Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::enq] /\
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::reset] /\
 IMCFetchNonemptyRequestTags.IMCFetchNonemptyRequestTags.joint choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices after)
 (FetchRequestTagHistory.FetchRequestTagHistory.next_cache(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache relay)
 (FetchRequestTagHistory.FetchRequestTagHistory.next_relay(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))relay)
 (FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache)).
Proof.
 move=>Initialize Domain Past Link[[History[Cache Entries]][Empty Tagged]].
 have Reached:=IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.current_reached choices initial whole before records Past.
 have Select:=IMCFetchRequestDirect.IMCFetchRequestDirect.actual_direct choices reset_sample initial whole Initialize Domain before records Past.
 have Accepted:=IMCFetchRequestDirect.IMCFetchRequestDirect.actual_cache_capture_accepted choices reset_sample initial whole Initialize Domain before records Past.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels credit query output v0 v1 Actual Prefix Trace1].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in History,Reached,Select,Accepted,Empty|-*.
 have NoTagIdle:cache=None ->Store.acc 5591%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=zeros 3.
 { move=>NoneTag. exact(IMCFetchNonemptyRequestTags.IMCFetchNonemptyRequestTags.idle_current v0(Empty NoneTag)). }
 destruct History as[PhysicalHistory[ReachCache[ReachRelay ReachEntries]]].
 have[head[enq[reset[Bound[Head[Enq[Reset NextPhysical]]]]]]]:=FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.actual_step choices k older i0 s0 cache relay q v0 PhysicalHistory.
 have[NextCache NextRelay]:=FetchRequestTagReachedPrefix.FetchRequestTagReachedPrefix.tags_advance choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache relay Reached ReachCache ReachRelay.
 have NextReachedEntries:=FetchRequestTagReachedPrefix.FetchRequestTagReachedPrefix.entries_advance choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache q reset head enq Reached ReachCache ReachEntries.
 exists head,enq,reset. split;first exact Bound. split;first exact Head. split;first exact Enq. split;first exact Reset.
 split.
 + split.
   * exact(conj NextPhysical(conj NextCache(conj NextRelay NextReachedEntries))).
   * split.
     -- exact(IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.advance_cache k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache relay Cache Select Accepted).
     -- exact(IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.advance_entries k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache q reset head enq Cache Entries).
 + split.
   * move=>NextNone. unfold FetchRequestTagHistory.FetchRequestTagHistory.next_cache in NextNone.
     case Hold:(is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))in NextNone.
     -- exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
        exact(CacheNoCaptureIdleStep.CacheNoCaptureIdleStep.idle_no_capture_next v0(NoTagIdle NextNone)Hold).
     -- unfold FetchRequestTagHistory.FetchRequestTagHistory.selected in NextNone. rewrite Select /= in NextNone. discriminate NextNone.
   * apply(IMCFetchNonemptyRequestTags.IMCFetchNonemptyRequestTags.entries_advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)cache q reset head enq Tagged);last exact Enq.
     move=>NoneTag. exact(FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue v0(NoTagIdle NoneTag)).
Qed.
End IMCFetchNonemptyRequestTagsStep.
