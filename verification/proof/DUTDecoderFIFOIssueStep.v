From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTDecoderFIFOExecution DUTDecoderFIFOIssuePrefix DUTQueueIssueDequeue.
Module DUTDecoderFIFOIssueStep.
Module F:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.
Module I:=DUTDecoderFIFOIssuePrefix.DUTDecoderFIFOIssuePrefix.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module H:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Definition mutation store head tail valid flush(items:seq H.packet_origin)k:=
 if ~~is_zero(Store.acc 2%num store)||flush then[::]else
 drop(if is_zero(Store.acc 8324%num store)then 0 else 1)items++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail&&valid
  then[::H.InputPacket k false store]else[::]).
Theorem link_flow choices initial whole before after origins items:
 F.flow choices initial whole before origins items ->P.link Q.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 exists valid r0 r1 flush,
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))
 (F.head choices before)(F.tail choices before)valid false r0 r1 flush /\
 F.flow choices initial whole after
 (H.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins)
 (mutation(A.lane_store(P.actual choices before))(F.head choices before)(F.tail choices before)valid flush items(P.cycle choices before)).
Proof.
 move=>Flow Link Eval.
 have[_ Contents]:=F.flow_facts choices initial whole before origins items Flow.
 have Facts:=F.pointer_facts choices initial whole before origins items Flow.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 cbn[P.actual P.point_of P.cycle P.states P.inputs F.head F.tail]in Flow,Contents,Facts,Eval|-*.
 have[valid[r0[r1[flush[Control FIFO]]]]]:=DUTQueueSinglePacketAdvance.DUTQueueSinglePacketAdvance.actual_contents k choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 origins v0 v1 Facts.
 have Count:=DUTQueueIssueDequeue.DUTQueueIssueDequeue.control_dequeue v0 Facts r0 r1 flush(proj1(proj2(proj2(proj2 Control)))).
 rewrite Count in FIFO.
 exists valid,r0,r1,flush. split;first exact Control.
 unfold mutation. rewrite Contents -FIFO.
 exact(F.step choices initial whole _ _ origins items Flow
  (P.link_next Q.LoadQueue choices initial whole k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace)Eval).
Qed.
(* A real issue removes exactly the earliest packet, unless the same real
   reset/flush cancels the queue. There is no nonempty/head caller premise. *)
Theorem actual_issue_step choices initial whole before after records:
 S.execution choices initial whole before records ->P.link Q.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before)))=false ->
 exists origins items id source rest valid r0 r1 flush,
 F.flow choices initial whole before origins items /\items=H.InputPacket id false source::rest /\
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))
 (F.head choices before)(F.tail choices before)valid false r0 r1 flush /\
 F.flow choices initial whole after
 (H.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins)
 (if ~~is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))||flush then[::]else rest++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(F.head choices before)(F.tail choices before)&&valid
  then[::H.InputPacket(P.cycle choices before)false(A.lane_store(P.actual choices before))]else[::])).
Proof.
 move=>Execution Link Eval Issue.
 have[origins[items[id[source[rest[capture[capture_records[distance[Flow[Head Other]]]]]]]]]]:=I.actual_issue_head choices initial whole before records Execution Issue.
 have[valid[r0[r1[flush[Control Next]]]]]:=link_flow choices initial whole before after origins items Flow Link Eval.
 exists origins,items,id,source,rest,valid,r0,r1,flush.
 split;first exact Flow. split;first exact Head. split;first exact Control.
 unfold mutation in Next. rewrite Issue Head /= drop0 in Next. exact Next.
Qed.
Print Assumptions actual_issue_step.
End DUTDecoderFIFOIssueStep.
