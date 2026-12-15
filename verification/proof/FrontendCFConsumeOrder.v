From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTFrontendPipelineHistory DUTFrontendPipelineWitness LoadSynchronizedReceiptExecution EXMemoryReportExecutionAncestorFacts.
Module FrontendCFConsumeOrder.







Definition consumed(store:Store.t)(entry:NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin):NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=
 if is_zero(Store.acc 1343%num store)&&is_zero(Store.acc 47254%num store)&&
    ~~is_zero(Store.acc 47257%num store)then entry else None.
Definition remember store entry(last:option nat):option nat:=
 match consumed store entry with Some(id,_)=>Some id|None=>last end.
Definition ordered k(entry:NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)(last:option nat):Prop:=
 NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded k last /\
 match entry with None=>True|Some(id,_)=>Nat.lt id k /\NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes last(Some id)end.
Lemma advance_order k store entry last:
 ordered k entry last ->
 ordered k.+1(NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance k store entry)(remember store entry last).
Proof.
 destruct entry as[[id source]|];destruct last as[last|];
 unfold ordered,NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded,NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes,NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance,remember,consumed;
 case:(is_zero(Store.acc 1343%num store));
 case:(is_zero(Store.acc 47254%num store));
 case:(is_zero(Store.acc 47215%num store));
 case:(is_zero(Store.acc 47257%num store));cbn;intuition lia.
Qed.
Lemma consumed_order k store entry last id source:
 ordered k entry last ->consumed store entry=Some(id,source) ->
 Nat.lt id k /\NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes last(Some id).
Proof.
 unfold consumed. case:(is_zero(Store.acc 1343%num store)&&is_zero(Store.acc 47254%num store)&& ~~is_zero(Store.acc 47257%num store));last discriminate.
 move=>Order At. rewrite At in Order. exact(proj2 Order).
Qed.
Lemma consumed_present store entry id source:
 consumed store entry=Some(id,source) ->entry=Some(id,source).
Proof.
 unfold consumed.
 case:(is_zero(Store.acc 1343%num store)&&is_zero(Store.acc 47254%num store)&& ~~is_zero(Store.acc 47257%num store));[exact(fun At=>At)|discriminate].
Qed.
(* This state follows the actual S links. Reset/flush cancel the buffered
   capture; a simultaneous consume and capture consumes the old source and
   stores the fresh current-cycle source. *)
Inductive flow choices initial whole:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin->option nat->Prop:=
| start:forall reset_inputs inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states ->
 flow choices initial whole(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)None None
| step:forall before after entry last,
 flow choices initial whole before entry last ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 flow choices initial whole after
 (NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry)
 (remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry last).
Lemma flow_facts choices initial whole current entry last:
 flow choices initial whole current entry last ->
 NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)entry /\
 ordered(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)entry last.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last Past IH Link Eval].
 - split;first exact(NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.first choices reset_inputs initial 0 inputs states view Init Eval).
   exact(conj I I).
 - have[History Order]:=IH.
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]in History,Order,Eval|-*.
   split;first exact(NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.next choices k older i0 s0 i1 s1 entry v0 v1 History Eval).
   exact(advance_order _ _ _ _ Order).
Qed.
Theorem actual_prefix choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists entry last,flow choices initial whole current entry last.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None,None. exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[entry[last Flow]]:=IH.
   eexists; eexists. exact(step choices initial whole before after entry last Flow Link Eval).
Qed.
Theorem actual_link_consumption choices initial whole before after records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 exists entry last,
 flow choices initial whole before entry last /\
 flow choices initial whole after(NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry)
  (remember(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry last) /\
 forall id source,consumed(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))entry=Some(id,source) ->
 Nat.lt id(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before) /\NutProof.EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.precedes last(Some id) /\NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id source.
Proof.
 move=>Execution Link Eval. have[entry[last Flow]]:=actual_prefix choices initial whole before records Execution.
 have[History Order]:=flow_facts choices initial whole before entry last Flow.
 exists entry,last. split;first exact Flow.
 split;first exact(step choices initial whole before after entry last Flow Link Eval).
 move=>id source At. have[Age Earlier]:=consumed_order _ _ _ _ _ _ Order At.
 have Present:=consumed_present _ _ _ _ At.
 have[_ Event]:=NutProof.DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.origin_has_capture choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)entry History id source Present.
 exact(conj Age(conj Earlier Event)).
Qed.
Print Assumptions actual_link_consumption.
End FrontendCFConsumeOrder.
