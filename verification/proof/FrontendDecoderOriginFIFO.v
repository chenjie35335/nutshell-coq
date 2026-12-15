From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderOwnerLedger FrontendDecoderIssueSource DUTDecoderFIFOIssuePrefix FrontendDecoderPacketSources DUTDecoderFIFOIssueStep.
Module FrontendDecoderOriginFIFO.










Definition label(sources:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)(packet:DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=
 match packet with DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared=>None|DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue _ _=>sources enqueue end.
Definition labels sources items:=map(label sources)items.
Lemma old_labels choices initial whole current entry last origins items sources:
 FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 labels(FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)entry sources)items=labels sources items.
Proof.
 move=>Flow. have[_ Decoder]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History Contents]:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Decoder.
 unfold labels. apply List.map_ext_in. move=>packet Member.
 rewrite Contents /QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents in Member.
 apply List.in_map_iff in Member. destruct Member as[i[At Bound]]. subst packet.
 have Position:(Nat.modulo(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices current+i)4)<4.
 { apply/ltP. apply Nat.mod_upper_bound. discriminate. }
 case Packet:(origins(Nat.modulo(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices current+i)4))=>[|enqueue second store];first reflexivity.
 have[Earlier _]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History _ enqueue second store Position Packet.
 have Different:Nat.eqb enqueue(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)=false.
 { apply Nat.eqb_neq. move=>Same. rewrite Same ltnn in Earlier. discriminate Earlier. }
 by rewrite /label /FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record Different.
Qed.
Theorem actual_step choices initial whole before after entry last origins items sources:
 FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole before entry last origins items sources ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 exists valid r0 r1 flush,
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))
 (DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)valid false r0 r1 flush /\
 labels(FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry sources)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices after)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices after)
 (DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualFlatEdgeView.ActualFlatEdgeView.view_types(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins))=
 if ~~is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))||flush then[::]else
 drop(if is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))then 0 else 1)(labels sources items)++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid
 then[::entry]else[::]).
Proof.
 move=>Flow Link Eval. have[_ Decoder]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have[valid[r0[r1[flush[Control Next]]]]]:=DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.link_flow _ _ _ _ _ _ _ Decoder Link Eval.
 have[_ Contents]:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Next.
 exists valid,r0,r1,flush. split;first exact Control.
 rewrite -Contents /DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.mutation.
 case:(~~is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))||flush);first reflexivity.
 rewrite /labels map_cat map_drop.
 have Old:=old_labels _ _ _ _ _ _ _ _ _ Flow.
 unfold labels in Old. rewrite Old.
 case:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid);last reflexivity.
 by rewrite /= /label /FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record Nat.eqb_refl.
Qed.
Theorem actual_issue_prefix choices initial whole current entry last origins items sources:
 FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 take(if is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then 0 else 1)(labels sources items)=
 if is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))then[::]
 else[::FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected origins sources(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))].
Proof.
 move=>Flow. case Issue:(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));first by rewrite take0.
 have[enqueue[second[store[id[capture[At[Source[Event Other]]]]]]]]:=FrontendDecoderIssueSource.FrontendDecoderIssueSource.actual_issue _ _ _ _ _ _ _ _ _ Flow Issue.
 have[_ Decoder]:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History Contents]:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Decoder.
 have Facts:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Decoder.
 have[HB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
 have[TB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ Facts.
 have Different:=DUTQueueIssueNonempty.DUTQueueIssueNonempty.issue_distinct_pointers(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Facts Issue.
 have[rest Front]:=DUTDecoderFIFOIssuePrefix.DUTDecoderFIFOIssuePrefix.ring_head _ _ origins HB TB Different.
 have Item:items=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue second store::rest by rewrite Contents Front At.
 by rewrite/labels Item /= /label /FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected At Source /= take0.
Qed.
Print Assumptions actual_issue_prefix.
Print Assumptions actual_step.
End FrontendDecoderOriginFIFO.
