From Coq Require Import List Lia Arith ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require QueueSinglePacketFIFO DUTQueueSinglePacketAdvance LoadSynchronizedReceiptExecution DUTQueueOriginWrittenHistory DUTQueueIssueOrigin DUTQueueNoSecondCapture DUTQueueHeadInitial DUTQueuePacketInitial.
Module DUTDecoderFIFOExecution.








Definition head choices(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=to_nat(Store.acc 314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Definition tail choices(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))).
Inductive flow choices initial whole:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->(nat->NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin)->seq NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin->Prop:=
| start:forall reset_inputs inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states ->
 flow choices initial whole(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared)[::]
| step:forall before after origins items,
 flow choices initial whole before origins items ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 flow choices initial whole after
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins)
 (NutProof.QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(head choices after)(tail choices after)
  (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins)).
Theorem flow_facts choices initial whole current origins items:
 flow choices initial whole current origins items ->
 NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)origins /\
 items=NutProof.QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(head choices current)(tail choices current)origins.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after origins items Past IH Link Eval].
 - split;first exact(NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_first choices reset_inputs initial 0 inputs states view Init Eval).
   have Head:=DUTQueueHeadInitial.DUTQueueHeadInitial.first_head_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0) inputs states view Init.
   have Tail:=DUTQueuePacketInitial.DUTQueuePacketInitial.first_tail_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0) inputs states view Init.
   change([::]=NutProof.QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(to_nat(Store.acc 314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared)).
   rewrite Head Tail. reflexivity.
 - have[History _]:=IH.
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]in History,Eval|-*.
   split;first exact(NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_next choices k older i0 s0 i1 s1 origins v0 v1 History Eval).
   reflexivity.
Qed.
Theorem actual_prefix choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists origins items,flow choices initial whole current origins items.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared),[::]. exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[origins[items Flow]]:=IH. eexists; eexists.
   exact(step choices initial whole before after origins items Flow Link Eval).
Qed.
Lemma pointer_facts choices initial whole current origins items:
 flow choices initial whole current origins items ->
 DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Flow. have[History _]:=flow_facts choices initial whole current origins items Flow.
 have[state[Root[Pointer Written]]]:=DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.history_written choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)origins History.
 have Other:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current). rewrite Root in Other. have Same:=Some_inj Other. subst state.
 exact Pointer.
Qed.
Theorem actual_link_fifo choices initial whole before after records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 exists origins items valid r0 r1 flush,
 flow choices initial whole before origins items /\
 flow choices initial whole after
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins)
 (if ~~is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))||flush then[::]else
 drop(QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue(head choices before)(tail choices before)r0 r1)items++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(head choices before)(tail choices before)&&valid
  then[::NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))]else[::])).
Proof.
 move=>Execution Link Eval. have[origins[items Flow]]:=actual_prefix choices initial whole before records Execution.
 have[_ Contents]:=flow_facts choices initial whole before origins items Flow.
 have Facts:=pointer_facts choices initial whole before origins items Flow.
 have Advance:=DUTQueueSinglePacketAdvance.DUTQueueSinglePacketAdvance.actual_contents.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs head tail]in Flow,Contents,Facts,Eval|-*.
 have[valid[r0[r1[flush[Control FIFO]]]]]:=Advance k choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 origins v0 v1 Facts.
 exists origins,items,valid,r0,r1,flush. split;first exact Flow.
 rewrite Contents -FIFO.
 exact(step choices initial whole _ _ origins items Flow
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace)Eval).
Qed.
Print Assumptions actual_link_fifo.
End DUTDecoderFIFOExecution.
