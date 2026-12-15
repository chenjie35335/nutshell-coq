From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendDecoderEnqueueConsumed DUTQueueSinglePacketAdvance DecoderRedirectCancelStep FetchRedirectCancellation.
Module FrontendDecoderLogicalEnqueue.


  



Theorem actual_flush_equal {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 1876%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 rewrite(DecoderRedirectCancelStep.DecoderRedirectCancelStep.actual_decoder_flush view).
 exact(Logic.eq_sym(proj1(proj2(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view)))).
Qed.
Lemma control_enqueue_selected te store head tail valid r0 r1 flush:
 head<4 ->
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view te store head tail valid false r0 r1 flush ->
 is_zero(Store.acc 2%num store)=true ->NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail&&valid=true ->
 NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select head te store=NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0.
Proof.
 move=>Bound Control Reset Enqueue.
 have At:=DUTQueueSinglePacketAdvance.DUTQueueSinglePacketAdvance.control_slot
  0 te store(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared)head tail valid r0 r1 flush head Bound Bound Control.
 unfold QueueSinglePacketFIFO.QueueSinglePacketFIFO.update in At.
 rewrite Reset Enqueue eqxx /= in At.
 unfold NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance in At.
 case Selected:(NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select head te store)in At;try discriminate At.
 exact Selected.
Qed.
(* The guard is the actual logical enqueue branch of FIFO mutation.
   Its reset/flush alternatives cancel the queue rather than restricting runs. *)
Theorem actual_logical_consume choices initial whole current entry last origins items sources valid r0 r1 flush:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view
  (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))
  (NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices current)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices current)valid false r0 r1 flush ->
 is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 NutProof.QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices current)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices current)&&valid=true ->
 is_zero(Store.acc 1876%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))entry=entry.
Proof.
 move=>Flow Control Reset Enqueue Clear.
 have[_ Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have Facts:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Decoder.
 have[Bound _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
 have Selected:=control_enqueue_selected _ _ _ _ _ _ _ _ Bound Control Reset Enqueue.
 have FrontClear:is_zero(Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
 { rewrite -(actual_flush_equal(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)). exact Clear. }
 exact(NutProof.FrontendDecoderEnqueueConsumed.FrontendDecoderEnqueueConsumed.actual_consumed_if_clear _ _ _ _ _ _ _ _ _ (NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices current)Flow Selected FrontClear).
Qed.
Print Assumptions actual_logical_consume.
End FrontendDecoderLogicalEnqueue.
