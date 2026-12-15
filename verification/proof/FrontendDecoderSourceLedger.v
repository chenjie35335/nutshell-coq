From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendCFConsumeOrder DUTDecoderFIFOExecution.
Module FrontendDecoderSourceLedger.











Definition record (k:nat)(entry:NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)(sources:nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin) id:=
 if Nat.eqb id k then entry else sources id.
(* Capture-to-enqueue associations are recorded before the simultaneous
   capture/consume update; an arriving frontend capture cannot replace the
   old entry being enqueued on that edge. Both queues follow one S.next. *)
Inductive flow choices initial whole:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin->option nat->(nat->NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin)->seq NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin->(nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)->Prop:=
| start:forall reset_inputs inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 flow choices initial whole(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 None None(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared)[::](fun _=>None)
| step:forall before after entry last origins items sources,
 flow choices initial whole before entry last origins items sources ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 flow choices initial whole after
 (NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry)
 (NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry last)
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices after)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices after)
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins))
 (record(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry sources).
Theorem histories choices initial whole current entry last origins items sources:
 flow choices initial whole current entry last origins items sources ->
 NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow choices initial whole current entry last /\ NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole current origins items.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources Past IH Link Eval].
 - split;[exact(NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.start choices initial whole reset_inputs inputs states view Init Eval)|exact(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.start choices initial whole reset_inputs inputs states view Init Eval)].
 - have[Front Decoder]:=IH. split.
   + exact(NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.step choices initial whole before after entry last Front Link Eval).
   + exact(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.step choices initial whole before after origins items Decoder Link Eval).
Qed.
Theorem actual_prefix choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists entry last origins items sources,flow choices initial whole current entry last origins items sources.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None,None,(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared),[::],(fun _=>None).
   exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[entry[last[origins[items[sources Flow]]]]]:=IH.
   eexists; eexists; eexists; eexists; eexists.
   exact(step choices initial whole before after entry last origins items sources Flow Link Eval).
Qed.
Theorem source_capture choices initial whole current entry last origins items sources:
 flow choices initial whole current entry last origins items sources ->
 forall enqueue id capture,sources enqueue=Some(id,capture) ->
 id<enqueue /\ NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources Past IH Link Eval];move=>enqueue id capture At.
 - discriminate At.
 - unfold record in At. case Eq:(Nat.eqb enqueue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At.
   + apply Nat.eqb_eq in Eq. subst enqueue.
     have[Front _]:=histories _ _ _ _ _ _ _ _ _ Past.
     have[History _]:=NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Front.
     exact(NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.origin_has_capture _ _ _ _ History id capture At).
   + exact(IH enqueue id capture At).
Qed.
Print Assumptions source_capture.
End FrontendDecoderSourceLedger.
