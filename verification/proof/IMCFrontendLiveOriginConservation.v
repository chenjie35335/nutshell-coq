From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendDecoderOriginFIFO IMCFrontendBufferOriginConservation IMCFrontendBackendSlotOriginConservation FrontendDecoderLogicalEnqueue PipelineResetCoherence FetchResetAliases FetchRedirectCancellation.
Module IMCFrontendLiveOriginConservation.
Definition fresh choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):seq DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=
 if is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then[::]
 else[::Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current,ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))].
Definition next_live choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)entry origins sources owners:=
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)in
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices after(DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)store entry)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices after)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices after)
 (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))store origins))
 (FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry sources)
 (FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)store(FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected origins sources store)owners).

Lemma transfer_and_capture (oldex queued enqueue oldbuffer newbuffer added:seq DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin) amount:
 enqueue++newbuffer=oldbuffer++added ->
 (oldex++take amount queued)++(drop amount queued++enqueue)++newbuffer=
 (oldex++queued++oldbuffer)++added.
Proof.
 move=>BufferEq.
 by rewrite -!catA (catA(take amount queued)) cat_take_drop BufferEq.
Qed.

Theorem actual_step choices initial whole before after records entry last origins items sources owners:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 next_live choices before after entry origins sources owners=
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before))++
 map(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.decoder_origin sources)items++IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins entry)++fresh choices before.
Proof.
 move=>Run Flow Link Eval Core Top NoRedirect.
 have Decoder:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[valid[r0[r1[flush[Control Queue]]]]]:=FrontendDecoderOriginFIFO.FrontendDecoderOriginFIFO.actual_step _ _ _ _ _ _ _ _ _ _ Decoder Link Eval.
 have FrontReset:is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true
   by rewrite(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
 have[_[FlushWord _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
 have FrontClear:is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true by rewrite FlushWord NoRedirect.
 have QueueClear:is_zero(Store.acc 1876%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true
   by rewrite(FrontendDecoderLogicalEnqueue.FrontendDecoderLogicalEnqueue.actual_flush_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
 have FlushValue:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1876%num(Fuint 1)[::flush](proj1(proj2(proj2(proj2 Control))))ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
 have NoFlush:flush=false.
 { rewrite(proj2 FlushValue)in QueueClear. destruct flush;[discriminate QueueClear|reflexivity]. }
 rewrite Top NoFlush /= in Queue.
 have Slot:=IMCFrontendBackendSlotOriginConservation.IMCFrontendBackendSlotOriginConservation.actual_link _ _ _ _ _ _ _ _ _ _ _ _ Run Flow Link Core NoRedirect.
 have Issue:=FrontendDecoderOriginFIFO.FrontendDecoderOriginFIFO.actual_issue_prefix _ _ _ _ _ _ _ _ _ Decoder.
 have BufferEq:=IMCFrontendBufferOriginConservation.IMCFrontendBufferOriginConservation.actual_flow _ _ _ _ _ _ _ _ _ Decoder FrontReset FrontClear.
 have Gate:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2225%num(Fuint 1)
 [::QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&(valid||false)]
 (proj1(proj2 Control))ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 rewrite orbF in Gate.
 have EnqueueBuffer:
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid then[::entry]else[::])++
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins(DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry)=
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins entry++fresh choices before.
 { rewrite(proj2 Gate)in BufferEq. unfold fresh.
   case:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid)in BufferEq|-*;exact BufferEq. }
 unfold next_live,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins. cbn zeta.
 change
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins(FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected origins sources(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))owners)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after))++
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins(FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected origins sources(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))owners)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after))++
 FrontendDecoderOriginFIFO.FrontendDecoderOriginFIFO.labels(FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry sources)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices after)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices after)(DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins))++
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins(DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry)=
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins owners(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before))++FrontendDecoderOriginFIFO.FrontendDecoderOriginFIFO.labels sources items++IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.buffered_origins entry)++fresh choices before).
 rewrite (catA (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins _ _)) Slot Queue.
 change (take(if is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))then 0 else 1)(FrontendDecoderOriginFIFO.FrontendDecoderOriginFIFO.labels sources items)=IMCFrontendBackendSlotOriginConservation.IMCFrontendBackendSlotOriginConservation.issued(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected origins sources(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Issue.
 rewrite -Issue. exact(transfer_and_capture _ _ _ _ _ _ _ EnqueueBuffer).
Qed.
Theorem actual_retirement_step choices initial whole before after records entry last origins items sources owners:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole before entry last origins items sources owners ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
 next_live choices before after entry origins sources owners=
 drop(match IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before with None=>0|Some _=>1 end)
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins choices before entry items sources owners)++fresh choices before.
Proof.
 move=>Run Flow Link Eval Core Top NoRedirect.
 rewrite(actual_step choices initial whole before after records entry last origins items sources owners Run Flow Link Eval Core Top NoRedirect).
 have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
 rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner Same Core /IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.live_origins.
 case:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before))=>[owner|];by rewrite/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.slot_origins /= drop0.
Qed.
End IMCFrontendLiveOriginConservation.
