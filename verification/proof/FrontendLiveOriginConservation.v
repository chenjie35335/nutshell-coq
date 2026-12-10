From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendDecoderOriginFIFO FrontendBufferOriginConservation FrontendBackendSlotOriginConservation FrontendDecoderLogicalEnqueue PipelineResetCoherence FetchResetAliases FetchRedirectCancellation.
Module FrontendLiveOriginConservation.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module D:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module FIFO:=FrontendDecoderOriginFIFO.FrontendDecoderOriginFIFO.
Module Buffer:=FrontendBufferOriginConservation.FrontendBufferOriginConservation.
Module Slots:=FrontendBackendSlotOriginConservation.FrontendBackendSlotOriginConservation.
Definition fresh choices(current:P.point choices):seq H.origin:=
 if is_zero(Store.acc 47215%num(A.lane_store(P.actual choices current)))then[::]
 else[::Some(P.cycle choices current,A.lane_store(P.actual choices current))].
Definition next_live choices(before after:P.point choices)entry origins sources owners:=
 let store:=A.lane_store(P.actual choices before)in
 J.live_origins choices after(H.advance(P.cycle choices before)store entry)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(D.head choices after)(D.tail choices after)
 (O.advance(P.cycle choices before)(V.view_types(P.actual choices before))store origins))
 (L.record(P.cycle choices before)entry sources)
 (G.record(P.cycle choices before)store(G.selected origins sources store)owners).

Lemma transfer_and_capture (oldex queued enqueue oldbuffer newbuffer added:seq H.origin) amount:
 enqueue++newbuffer=oldbuffer++added ->
 (oldex++take amount queued)++(drop amount queued++enqueue)++newbuffer=
 (oldex++queued++oldbuffer)++added.
Proof.
 move=>BufferEq.
 by rewrite -!catA (catA(take amount queued)) cat_take_drop BufferEq.
Qed.

Theorem actual_step choices initial whole before after records entry last origins items sources owners:
 S.execution choices initial whole before records ->
 G.flow choices initial whole before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 next_live choices before after entry origins sources owners=
 (J.slot_origins owners(T.ex_token(P.tokens choices before))++
 map(J.decoder_origin sources)items++J.buffered_origins entry)++fresh choices before.
Proof.
 move=>Run Flow Link Eval Core Top NoRedirect.
 have Decoder:=G.decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[valid[r0[r1[flush[Control Queue]]]]]:=FIFO.actual_step _ _ _ _ _ _ _ _ _ _ Decoder Link Eval.
 have FrontReset:is_zero(Store.acc 1343%num(A.lane_store(P.actual choices before)))=true
   by rewrite(FetchResetAliases.FetchResetAliases.shared_reset(P.actual choices before)).
 have[_[FlushWord _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(P.actual choices before).
 have FrontClear:is_zero(Store.acc 47254%num(A.lane_store(P.actual choices before)))=true by rewrite FlushWord NoRedirect.
 have QueueClear:is_zero(Store.acc 1876%num(A.lane_store(P.actual choices before)))=true
   by rewrite(FrontendDecoderLogicalEnqueue.FrontendDecoderLogicalEnqueue.actual_flush_equal(P.actual choices before)).
 have FlushValue:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1876%num(Fuint 1)[::flush](proj1(proj2(proj2(proj2 Control))))ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
 have NoFlush:flush=false.
 { rewrite(proj2 FlushValue)in QueueClear. destruct flush;[discriminate QueueClear|reflexivity]. }
 rewrite Top NoFlush /= in Queue.
 have Slot:=Slots.actual_link _ _ _ _ _ _ _ _ _ _ _ _ Run Flow Link Core NoRedirect.
 have Issue:=FIFO.actual_issue_prefix _ _ _ _ _ _ _ _ _ Decoder.
 have BufferEq:=Buffer.actual_flow _ _ _ _ _ _ _ _ _ Decoder FrontReset FrontClear.
 have Gate:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2225%num(Fuint 1)
 [::QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(D.head choices before)(D.tail choices before)&&(valid||false)]
 (proj1(proj2 Control))ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 rewrite orbF in Gate.
 have EnqueueBuffer:
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(D.head choices before)(D.tail choices before)&&valid then[::entry]else[::])++
 J.buffered_origins(H.advance(P.cycle choices before)(A.lane_store(P.actual choices before))entry)=
 J.buffered_origins entry++fresh choices before.
 { rewrite(proj2 Gate)in BufferEq. unfold fresh.
   case:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(D.head choices before)(D.tail choices before)&&valid)in BufferEq|-*;exact BufferEq. }
 unfold next_live,J.live_origins. cbn zeta.
 change
 (J.slot_origins(G.record(P.cycle choices before)(A.lane_store(P.actual choices before))(G.selected origins sources(A.lane_store(P.actual choices before)))owners)(T.wb_token(P.tokens choices after))++
 J.slot_origins(G.record(P.cycle choices before)(A.lane_store(P.actual choices before))(G.selected origins sources(A.lane_store(P.actual choices before)))owners)(T.ex_token(P.tokens choices after))++
 FIFO.labels(L.record(P.cycle choices before)entry sources)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(D.head choices after)(D.tail choices after)(O.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins))++
 J.buffered_origins(H.advance(P.cycle choices before)(A.lane_store(P.actual choices before))entry)=
 (J.slot_origins owners(T.ex_token(P.tokens choices before))++FIFO.labels sources items++J.buffered_origins entry)++fresh choices before).
 rewrite (catA (J.slot_origins _ _)) Slot Queue.
 change (take(if is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before)))then 0 else 1)(FIFO.labels sources items)=Slots.issued(A.lane_store(P.actual choices before))(G.selected origins sources(A.lane_store(P.actual choices before))))in Issue.
 rewrite -Issue. exact(transfer_and_capture _ _ _ _ _ _ _ EnqueueBuffer).
Qed.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Theorem actual_retirement_step choices initial whole before after records entry last origins items sources owners:
 S.execution choices initial whole before records ->
 G.flow choices initial whole before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 next_live choices before after entry origins sources owners=
 drop(match E.retire_owner choices before with None=>0|Some _=>1 end)
 (J.live_origins choices before entry items sources owners)++fresh choices before.
Proof.
 move=>Run Flow Link Eval Core Top NoRedirect.
 rewrite(actual_step choices initial whole before after records entry last origins items sources owners Run Flow Link Eval Core Top NoRedirect).
 have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices before))(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before).
 rewrite/E.retire_owner Same Core /J.live_origins.
 case:(T.wb_token(P.tokens choices before))=>[owner|];by rewrite/J.slot_origins /= drop0.
Qed.
Print Assumptions actual_step.
Print Assumptions actual_retirement_step.
End FrontendLiveOriginConservation.
