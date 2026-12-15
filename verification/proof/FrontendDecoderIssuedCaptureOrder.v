From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderCaptureOrder DUTDecoderFIFOIssuePrefix.
Module FrontendDecoderIssuedCaptureOrder.








Definition amount store:=if is_zero(Store.acc 8324%num store)then 0 else 1.
Definition remember store(issued queued:seq nat):=issued++take(amount store)queued.
Lemma ordered_left last xs ys:NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ordered last(xs++ys)->NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ordered last xs.
Proof.
 move=>[Sorted Bound]. split.
 - clear Bound. revert ys Sorted. induction xs as[|x xs IH];move=>ys Sorted;first constructor.
   inversion Sorted as[|a l Tail Greater];subst. constructor;first exact(IH ys Tail).
   apply List.Forall_app in Greater. exact(proj1 Greater).
 - apply List.Forall_app in Bound. exact(proj1 Bound).
Qed.
Lemma ordered_partial last xs ys n:NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ordered last(xs++ys)->NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ordered last(xs++take n ys).
Proof.
 move=>Order. apply(ordered_left last(xs++take n ys)(drop n ys)).
 by rewrite -catA cat_take_drop.
Qed.
Lemma transfer_prefix(issued queued:seq nat)n(fresh:seq nat):
 (issued++take n queued)++(drop n queued++fresh)=(issued++queued)++fresh.
Proof. by rewrite -catA (catA (take n queued)) cat_take_drop catA. Qed.
Inductive flow choices initial whole:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin->option nat->(nat->NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin)->seq NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin->(nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)->seq nat->Prop:=
| start:forall reset_inputs inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states ->
 flow choices initial whole(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 None None(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared)[::](fun _=>None)[::]
| step:forall before after entry last origins items sources issued,
 flow choices initial whole before entry last origins items sources issued ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 flow choices initial whole after
 (NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry)
 (NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry last)
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices after)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices after)
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins))
 (NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry sources)
 (remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))issued(NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids sources items)).
Lemma decoder_flow choices initial whole current entry last origins items sources issued:
 flow choices initial whole current entry last origins items sources issued ->NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources issued Past IH Link Eval].
 - exact(NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.start choices initial whole reset_inputs inputs states view Init Eval).
 - exact(NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.step choices initial whole before after entry last origins items sources IH Link Eval).
Qed.
Theorem actual_prefix choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists entry last origins items sources issued,flow choices initial whole current entry last origins items sources issued.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None,None,(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared),[::],(fun _=>None),[::].
   exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[entry[last[origins[items[sources[issued Flow]]]]]]:=IH.
   eexists; eexists; eexists; eexists; eexists; eexists.
   exact(step choices initial whole before after entry last origins items sources issued Flow Link Eval).
Qed.
Theorem actual_order choices initial whole current entry last origins items sources issued:
 flow choices initial whole current entry last origins items sources issued ->
 NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ordered last(issued++NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids sources items).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources issued Past IH Link Eval].
 - split;constructor.
 - have Decoder:=decoder_flow _ _ _ _ _ _ _ _ _ _ Past.
   have[Front Queue]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Decoder.
   have[History Order]:=NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Front.
   have[valid[r0[r1[flush[Control Step]]]]]:=NutProof.FrontendDecoderCaptureFIFO.FrontendDecoderCaptureFIFO.actual_step _ _ _ _ _ _ _ _ _ _ Decoder Link Eval.
   have[Sorted Bound]:=IH.
   have NewBound:=NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.upper_remember(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry last(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))_ Order Bound.
   have Raised:NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ordered(NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry last)(issued++NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids sources items):=conj Sorted NewBound.
   unfold remember,amount,NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids. rewrite Step.
   case Cancel:(~~is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))||flush).
   { rewrite cats0. exact(ordered_partial _ _ _ _ Raised). }
   rewrite map_cat map_drop transfer_prefix.
   have QuietReset:is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
   { case Reset:(is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));first reflexivity. by rewrite Reset /= in Cancel. }
   have NoFlush:flush=false.
   { destruct flush;last reflexivity. rewrite orbT in Cancel. discriminate Cancel. }
   case Enqueue:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid);last by rewrite /= cats0;exact Raised.
   have Facts:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Queue.
   have[Head _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
   have Selected:=NutProof.FrontendDecoderLogicalEnqueue.FrontendDecoderLogicalEnqueue.control_enqueue_selected _ _ _ _ _ _ _ _ Head Control QuietReset Enqueue.
   have[id[capture[Entry Other]]]:=FrontendDecoderEnqueueSource.FrontendDecoderEnqueueSource.selected_entry _ _ _ _ _ _ _ _ _ _ Decoder Selected.
   have FlushValue:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1876%num(Fuint 1)[::flush](proj1(proj2(proj2(proj2 Control)))) ltac:(cbn[DUTQueueDequeueControl.DUTQueueDequeueControl.frontier List.In];tauto).
   have Clear:is_zero(Store.acc 1876%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true by rewrite(proj2 FlushValue)NoFlush.
   have Consumed:=NutProof.FrontendDecoderLogicalEnqueue.FrontendDecoderLogicalEnqueue.actual_logical_consume _ _ _ _ _ _ _ _ _ valid r0 r1 flush Decoder Control QuietReset Enqueue Clear.
   have Event:NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.consumed(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry=Some(id,capture) by rewrite Consumed Entry.
   have Greater:=NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.below_consumed _ _ _ _ id capture _ Order Event Bound.
   have Last:NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry last=Some id by rewrite /NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember Event.
   rewrite Entry in NewBound Last. rewrite Entry /=. split;first exact(NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.sorted_append _ _ Sorted Greater).
   apply List.Forall_app. split;first exact NewBound.
   constructor;last constructor. rewrite Last. exact(Nat.le_refl id).
Qed.
Theorem issued_strict choices initial whole current entry last origins items sources issued:
 flow choices initial whole current entry last origins items sources issued ->StronglySorted Nat.lt issued.
Proof. move=>Flow. exact(proj1(ordered_left _ _ _(actual_order _ _ _ _ _ _ _ _ _ _ Flow))). Qed.
Theorem actual_issue_label choices initial whole current entry last origins items sources issued:
 flow choices initial whole current entry last origins items sources issued ->
 is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists id capture,
 remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))issued(NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids sources items)=issued++[::id] /\
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\
 id<NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Proof.
 move=>Flow Issue. have Decoder:=decoder_flow _ _ _ _ _ _ _ _ _ _ Flow.
 have[_ Queue]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Decoder.
 have[History Contents]:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Queue.
 have Facts:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Queue.
 have[enqueue[second[store[At[Earlier Event]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture _ _ _ _ _ origins(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History Issue.
 have[HB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
 have[TB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ Facts.
 have Different:=DUTQueueIssueNonempty.DUTQueueIssueNonempty.issue_distinct_pointers(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Facts Issue.
 have[rest Head]:=DUTDecoderFIFOIssuePrefix.DUTDecoderFIFOIssuePrefix.ring_head _ _ origins HB TB Different.
 have Item:items=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue second store::rest by rewrite Contents Head At.
 have Supported:=FrontendDecoderPacketSources.FrontendDecoderPacketSources.actual_sources _ _ _ _ _ _ _ _ _ Decoder.
 have[First[id[capture[Source Other]]]]:=Supported _ enqueue second store TB At.
 have[Age Capture]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.source_capture _ _ _ _ _ _ _ _ _ Decoder enqueue id capture Source.
 exists id,capture. split.
 - by rewrite /remember /amount Issue /NutProof.FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids /NutProof.FrontendDecoderCaptureFIFO.FrontendDecoderCaptureFIFO.labels Item /= /NutProof.FrontendDecoderCaptureFIFO.FrontendDecoderCaptureFIFO.label Source /= take0.
 - exact(conj Capture(ltn_trans Age Earlier)).
Qed.
Print Assumptions actual_order.
End FrontendDecoderIssuedCaptureOrder.
