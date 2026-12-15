From Coq Require Import List Lia Arith ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTDecoderFIFOExecution DUTQueueIssueOrigin DUTQueueNoSecondCapture IMNoExceptionActualPoint.
Module DUTDecoderFIFOIssuePrefix.








Definition supported choices initial whole(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(origins:nat->NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin):Prop:=
 forall position id store,position<4 ->origins position=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id false store ->
 exists capture records distance,
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole capture records /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices capture=id /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole distance capture current /\
 NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices capture)=store /\NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id store.
Lemma advance_supported choices initial whole before after records origins:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 supported choices initial whole before origins ->
 supported choices initial whole after(NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins).
Proof.
 move=>Execution Link Old position id store Bound At. unfold NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance in At.
 case Selected:(NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))in At.
 - have[capture[prior[distance[Past[Cycle[Path[Source Reached]]]]]]]:=Old position id store Bound At.
   exists capture,prior,(Nat.add distance 1). split;first exact Past. split;first exact Cycle.
   split;last exact(conj Source Reached).
   apply(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.compose NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole distance 1 capture before after Path).
   exact(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole 0 before after after Link(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole after)).
 - discriminate At.
 - inversion At;subst id store. exists before,records,1.
   split;first exact Execution. split;first reflexivity.
   split;first exact(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.earlier NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole 0 before after after Link(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole after)).
   split;first reflexivity.
   exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole before records Execution).
 - discriminate At.
Qed.
Theorem actual_prefix choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists origins items,NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole current origins items /\supported choices initial whole current origins.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists(fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared),[::]. split;first exact(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.start choices initial whole reset_inputs inputs states view Init Eval).
   move=>position id store Bound At;discriminate At.
 - have[origins[items[Flow Support]]]:=IH. eexists;eexists.
   split;first exact(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.step choices initial whole before after origins items Flow Link Eval).
   exact(advance_supported _ _ _ _ _ _ _ Past Link Support).
Qed.
Lemma ring_head{T:Type}head tail(origins:nat->T):
 head<4 ->tail<4 ->head!=tail ->
 exists rest,QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents head tail origins=origins tail::rest.
Proof.
 move/ltP=>Head. move/ltP=>Tail. move=>Different.
 destruct head as[|[|[|[|head]]]];try lia;
 destruct tail as[|[|[|[|tail]]]];try lia;
 cbn[QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.count iota]in Different|-*;
 try discriminate Different;eexists;reflexivity.
Qed.
(* The same initialized ring history supplies its earliest packet.  The
   source is an actual ancestor of this exact S prefix, not another run
   chosen because it happens to have the same source cycle number. *)
Theorem actual_issue_head choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists origins items id source rest capture capture_records distance,
 NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow choices initial whole current origins items /\
 items=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id false source::rest /\
 id<NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current /\
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole capture capture_records /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices capture=id /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole distance capture current /\
 NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices capture)=source /\NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id source.
Proof.
 move=>Execution Issue. have[origins[items[Flow Support]]]:=actual_prefix choices initial whole current records Execution.
 have[History Contents]:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts choices initial whole current origins items Flow.
 have Facts:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts choices initial whole current origins items Flow.
 have[id[second[source[At[Earlier Event]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)origins(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History Issue.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first choices id second source Event. subst second.
 have[HB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
 have[TB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ Facts.
 have Different:=DUTQueueIssueNonempty.DUTQueueIssueNonempty.issue_distinct_pointers(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Facts Issue.
 have[rest Front]:=ring_head _ _ origins HB TB Different.
 have[capture[capture_records[distance[Past[Cycle[Path[Source Reached]]]]]]]:=Support _ id source TB At.
 exists origins,items,id,source,rest,capture,capture_records,distance.
 split;first exact Flow. split;first by rewrite Contents Front At.
 exact(conj Earlier(conj Past(conj Cycle(conj Path(conj Source Reached))))).
Qed.
Print Assumptions actual_issue_head.
End DUTDecoderFIFOIssuePrefix.
