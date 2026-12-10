From Coq Require Import List Lia Arith ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require QueueSinglePacketFIFO DUTQueueSinglePacketAdvance LoadSynchronizedReceiptExecution DUTQueueOriginWrittenHistory DUTQueueIssueOrigin DUTQueueNoSecondCapture DUTQueueHeadInitial DUTQueuePacketInitial.
Module DUTDecoderFIFOExecution.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module H:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module F:=QueueSinglePacketFIFO.QueueSinglePacketFIFO.
Definition head choices(current:P.point choices):=to_nat(Store.acc 314%num(A.lane_store(P.actual choices current))).
Definition tail choices(current:P.point choices):=to_nat(Store.acc 312%num(A.lane_store(P.actual choices current))).
Inductive flow choices initial whole:P.point choices->(nat->H.packet_origin)->seq H.packet_origin->Prop:=
| start:forall reset_inputs inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states ->
 flow choices initial whole(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)(fun _=>H.Cleared)[::]
| step:forall before after origins items,
 flow choices initial whole before origins items ->P.link Q.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 flow choices initial whole after
 (H.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins)
 (F.contents(head choices after)(tail choices after)
  (H.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins)).
Theorem flow_facts choices initial whole current origins items:
 flow choices initial whole current origins items ->
 H.origin_history choices(P.cycle choices current)(P.states choices current)origins /\
 items=F.contents(head choices current)(tail choices current)origins.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after origins items Past IH Link Eval].
 - split;first exact(H.origin_first choices reset_inputs initial 0 inputs states view Init Eval).
   have Head:=DUTQueueHeadInitial.DUTQueueHeadInitial.first_head_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0) inputs states view Init.
   have Tail:=DUTQueuePacketInitial.DUTQueuePacketInitial.first_tail_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0) inputs states view Init.
   change([::]=F.contents(to_nat(Store.acc 314%num(A.lane_store view)))(to_nat(Store.acc 312%num(A.lane_store view)))(fun _=>H.Cleared)).
   rewrite Head Tail. reflexivity.
 - have[History _]:=IH.
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.cycle P.states P.actual P.point_of]in History,Eval|-*.
   split;first exact(H.origin_next choices k older i0 s0 i1 s1 origins v0 v1 History Eval).
   reflexivity.
Qed.
Theorem actual_prefix choices initial whole current records:
 S.execution choices initial whole current records ->
 exists origins items,flow choices initial whole current origins items.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists(fun _=>H.Cleared),[::]. exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[origins[items Flow]]:=IH. eexists; eexists.
   exact(step choices initial whole before after origins items Flow Link Eval).
Qed.
Lemma pointer_facts choices initial whole current origins items:
 flow choices initial whole current origins items ->
 DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(A.lane_store(P.actual choices current)).
Proof.
 move=>Flow. have[History _]:=flow_facts choices initial whole current origins items Flow.
 have[state[Root[Pointer Written]]]:=DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.history_written choices(P.cycle choices current)(P.states choices current)origins History.
 have Other:=V.view_root(P.actual choices current). rewrite Root in Other. have Same:=Some_inj Other. subst state.
 exact Pointer.
Qed.
Theorem actual_link_fifo choices initial whole before after records:
 S.execution choices initial whole before records ->P.link Q.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 exists origins items valid r0 r1 flush,
 flow choices initial whole before origins items /\
 flow choices initial whole after
 (H.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins)
 (if ~~is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))||flush then[::]else
 drop(QueueRingActualControlAlgebra.QueueRingActualControlAlgebra.dequeue(head choices before)(tail choices before)r0 r1)items++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(head choices before)(tail choices before)&&valid
  then[::H.InputPacket(P.cycle choices before)false(A.lane_store(P.actual choices before))]else[::])).
Proof.
 move=>Execution Link Eval. have[origins[items Flow]]:=actual_prefix choices initial whole before records Execution.
 have[_ Contents]:=flow_facts choices initial whole before origins items Flow.
 have Facts:=pointer_facts choices initial whole before origins items Flow.
 have Advance:=DUTQueueSinglePacketAdvance.DUTQueueSinglePacketAdvance.actual_contents.
 destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
 cbn[P.actual P.point_of P.cycle P.states P.inputs head tail]in Flow,Contents,Facts,Eval|-*.
 have[valid[r0[r1[flush[Control FIFO]]]]]:=Advance k choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 origins v0 v1 Facts.
 exists origins,items,valid,r0,r1,flush. split;first exact Flow.
 rewrite Contents -FIFO.
 exact(step choices initial whole _ _ origins items Flow
  (P.link_next Q.LoadQueue choices initial whole k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace)Eval).
Qed.
Print Assumptions actual_link_fifo.
End DUTDecoderFIFOExecution.
