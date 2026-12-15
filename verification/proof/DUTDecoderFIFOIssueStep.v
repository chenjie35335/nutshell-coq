From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTDecoderFIFOExecution DUTDecoderFIFOIssuePrefix DUTQueueIssueDequeue.
Module DUTDecoderFIFOIssueStep.








Definition mutation store head tail valid flush(items:seq NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin)k:=
 if ~~is_zero(Store.acc 2%num store)||flush then[::]else
 drop(if is_zero(Store.acc 8324%num store)then 0 else 1)items++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail&&valid
  then[::NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket k false store]else[::]).
Theorem link_flow choices initial whole before after origins items:
 NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole before origins items ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 exists valid r0 r1 flush,
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))
 (NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)valid false r0 r1 flush /\
 NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole after
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins)
 (mutation(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)valid flush items(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)).
Proof.
 move=>Flow Link Eval.
 have[_ Contents]:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts choices initial whole before origins items Flow.
 have Facts:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts choices initial whole before origins items Flow.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail]in Flow,Contents,Facts,Eval|-*.
 have[valid[r0[r1[flush[Control FIFO]]]]]:=DUTQueueSinglePacketAdvance.DUTQueueSinglePacketAdvance.actual_contents k choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 origins v0 v1 Facts.
 have Count:=DUTQueueIssueDequeue.DUTQueueIssueDequeue.control_dequeue v0 Facts r0 r1 flush(proj1(proj2(proj2(proj2 Control)))).
 rewrite Count in FIFO.
 exists valid,r0,r1,flush. split;first exact Control.
 unfold mutation. rewrite Contents -FIFO.
 exact(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.step choices initial whole _ _ origins items Flow
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace)Eval).
Qed.
(* A real issue removes exactly the earliest packet, unless the same real
   reset/flush cancels the queue. There is no nonempty/head caller premise. *)
Theorem actual_issue_step choices initial whole before after records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 exists origins items id source rest valid r0 r1 flush,
 NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole before origins items /\items=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id false source::rest /\
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))
 (NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)valid false r0 r1 flush /\
 NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole after
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins)
 (if ~~is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))||flush then[::]else rest++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid
  then[::NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))]else[::])).
Proof.
 move=>Execution Link Eval Issue.
 have[origins[items[id[source[rest[capture[capture_records[distance[Flow[Head Other]]]]]]]]]]:=NutProof.DUTDecoderFIFOIssuePrefix.DUTDecoderFIFOIssuePrefix.actual_issue_head choices initial whole before records Execution Issue.
 have[valid[r0[r1[flush[Control Next]]]]]:=link_flow choices initial whole before after origins items Flow Link Eval.
 exists origins,items,id,source,rest,valid,r0,r1,flush.
 split;first exact Flow. split;first exact Head. split;first exact Control.
 unfold mutation in Next. rewrite Issue Head /= drop0 in Next. exact Next.
Qed.
Print Assumptions actual_issue_step.
End DUTDecoderFIFOIssueStep.
