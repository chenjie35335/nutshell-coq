From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendCFConsumeOrder DUTDecoderFIFOExecution.
Module FrontendDecoderSourceLedger.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module W:=DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.
Module F:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.
Module D:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module E:=LoFormalExpr.LoFormalExpr.
Definition record (k:nat)(entry:H.origin)(sources:nat->H.origin) id:=
 if Nat.eqb id k then entry else sources id.
(* Capture-to-enqueue associations are recorded before the simultaneous
   capture/consume update; an arriving frontend capture cannot replace the
   old entry being enqueued on that edge. Both queues follow one S.next. *)
Inductive flow choices initial whole:
 P.point choices->H.origin->option nat->(nat->O.packet_origin)->seq O.packet_origin->(nat->H.origin)->Prop:=
| start:forall reset_inputs inputs states
 (view:V.edge_view choices(E.Cycle 0)initial inputs states),
 R.eval_module choices E.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 R.eval_module choices(E.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 flow choices initial whole(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 None None(fun _=>O.Cleared)[::](fun _=>None)
| step:forall before after entry last origins items sources,
 flow choices initial whole before entry last origins items sources ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 R.eval_module choices(E.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 flow choices initial whole after
 (H.advance(P.cycle choices before)(A.lane_store(P.actual choices before))entry)
 (F.remember(A.lane_store(P.actual choices before))entry last)
 (O.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(D.head choices after)(D.tail choices after)
 (O.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins))
 (record(P.cycle choices before)entry sources).
Theorem histories choices initial whole current entry last origins items sources:
 flow choices initial whole current entry last origins items sources ->
 F.flow choices initial whole current entry last /\ D.flow choices initial whole current origins items.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources Past IH Link Eval].
 - split;[exact(F.start choices initial whole reset_inputs inputs states view Init Eval)|exact(D.start choices initial whole reset_inputs inputs states view Init Eval)].
 - have[Front Decoder]:=IH. split.
   + exact(F.step choices initial whole before after entry last Front Link Eval).
   + exact(D.step choices initial whole before after origins items Decoder Link Eval).
Qed.
Theorem actual_prefix choices initial whole current records:
 S.execution choices initial whole current records ->
 exists entry last origins items sources,flow choices initial whole current entry last origins items sources.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None,None,(fun _=>O.Cleared),[::],(fun _=>None).
   exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[entry[last[origins[items[sources Flow]]]]]:=IH.
   eexists; eexists; eexists; eexists; eexists.
   exact(step choices initial whole before after entry last origins items sources Flow Link Eval).
Qed.
Theorem source_capture choices initial whole current entry last origins items sources:
 flow choices initial whole current entry last origins items sources ->
 forall enqueue id capture,sources enqueue=Some(id,capture) ->
 id<enqueue /\ W.capture_event choices id capture.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources Past IH Link Eval];move=>enqueue id capture At.
 - discriminate At.
 - unfold record in At. case Eq:(Nat.eqb enqueue(P.cycle choices before))in At.
   + apply Nat.eqb_eq in Eq. subst enqueue.
     have[Front _]:=histories _ _ _ _ _ _ _ _ _ Past.
     have[History _]:=F.flow_facts _ _ _ _ _ _ Front.
     exact(W.origin_has_capture _ _ _ _ History id capture At).
   + exact(IH enqueue id capture At).
Qed.
Print Assumptions source_capture.
End FrontendDecoderSourceLedger.
