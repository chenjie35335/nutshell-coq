From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderIssueSource.
Module FrontendDecoderOwnerLedger.

   

Definition selected(origins:nat->NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin)(sources:nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)(store:Store.t):NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=
 match origins(to_nat(Store.acc 312%num store))with
 |NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue _ _=>sources enqueue|NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared=>None end.
Definition record k(store:Store.t)(source:NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)(owners:nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)owner:=
 if is_zero(Store.acc 8324%num store)then owners owner
 else if Nat.eqb owner k then source else owners owner.
Inductive flow choices initial whole:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin->option nat->(nat->NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin)->seq NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin->(nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)->(nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)->Prop:=
| start:forall reset_inputs inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states ->
 flow choices initial whole(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 None None(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared)[::](fun _=>None)(fun _=>None)
| step:forall before after entry last origins items sources owners,
 flow choices initial whole before entry last origins items sources owners ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 flow choices initial whole after
 (NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry)
 (NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry last)
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices after)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices after)
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins))
 (NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry sources)
 (record(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(selected origins sources(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))owners).
Lemma decoder_flow choices initial whole current entry last origins items sources owners:
 flow choices initial whole current entry last origins items sources owners ->
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval].
 - exact(NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.start choices initial whole reset_inputs inputs states view Init Eval).
 - exact(NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.step choices initial whole before after entry last origins items sources IH Link Eval).
Qed.
Theorem actual_prefix choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists entry last origins items sources owners,flow choices initial whole current entry last origins items sources owners.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None,None,(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared),[::],(fun _=>None),(fun _=>None).
   exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[entry[last[origins[items[sources[owners Flow]]]]]]:=IH.
   eexists; eexists; eexists; eexists; eexists; eexists.
   exact(step choices initial whole before after entry last origins items sources owners Flow Link Eval).
Qed.
Theorem owner_source choices initial whole current entry last origins items sources owners:
 flow choices initial whole current entry last origins items sources owners ->
 forall owner issue,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->
 exists id capture,owners owner=Some(id,capture) /\ NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture) /\
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num capture).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval];move=>owner issue At.
 - discriminate At.
 - have Decoder:=decoder_flow _ _ _ _ _ _ _ _ _ _ Past.
   have Update:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after=NutProof.EXFunctionHistory.EXFunctionHistory.record_issue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before).
   { destruct Link. reflexivity. }
   rewrite Update /NutProof.EXFunctionHistory.EXFunctionHistory.record_issue in At.
   unfold record.
   case Active:(is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in At|-*.
   + exact(IH owner issue At).
   + case Equal:(Nat.eqb owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At|-*.
     * inversion At;subst issue.
       have[enqueue[second[store[id[capture[Head[Source[Event[Earlier[PC[PNPC Branch]]]]]]]]]]]:=NutProof.FrontendDecoderIssueSource.FrontendDecoderIssueSource.actual_issue _ _ _ _ _ _ _ _ _ Decoder Active.
       exists id,capture. unfold selected. rewrite Head Source.
       exact(conj Logic.eq_refl(conj Event(conj PC(conj PNPC Branch)))).
     * exact(IH owner issue At).
Qed.
Print Assumptions owner_source.
End FrontendDecoderOwnerLedger.
