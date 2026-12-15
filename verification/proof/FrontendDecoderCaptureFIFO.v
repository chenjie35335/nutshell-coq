From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderPacketSources DUTDecoderFIFOIssueStep.
Module FrontendDecoderCaptureFIFO.






Definition label(sources:nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin)(packet:NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin):option nat:=
 match packet with NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared=>None|NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue _ _=>option_map fst(sources enqueue)end.
Definition labels sources items:=map(label sources)items.
Lemma old_labels choices initial whole current entry last origins items sources:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 labels(NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)entry sources)items=labels sources items.
Proof.
 move=>Flow. have[_ Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History Contents]:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Decoder.
 unfold labels. apply List.map_ext_in. move=>packet Member.
 rewrite Contents /QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents in Member.
 apply List.in_map_iff in Member. destruct Member as[i[At Bound]]. subst packet.
 have Position:(Nat.modulo(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices current+i)4)<4.
 { apply/ltP. apply Nat.mod_upper_bound. discriminate. }
 case Packet:(origins(Nat.modulo(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices current+i)4))=>[|enqueue second store];first reflexivity.
 have[Earlier _]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History _ enqueue second store Position Packet.
 have Different:Nat.eqb enqueue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)=false.
 { apply Nat.eqb_neq. move=>Same. rewrite Same ltnn in Earlier. discriminate Earlier. }
 by rewrite /label /NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record Different.
Qed.
Theorem actual_step choices initial whole before after entry last origins items sources:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole before entry last origins items sources ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 exists valid r0 r1 flush,
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))
 (NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)valid false r0 r1 flush /\
 labels(NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)entry sources)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices after)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices after)
 (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))origins))=
 if ~~is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))||flush then[::]else
 drop(if is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))then 0 else 1)(labels sources items)++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid
 then[::option_map fst entry]else[::]).
Proof.
 move=>Flow Link Eval. have[_ Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have[valid[r0[r1[flush[Control Next]]]]]:=NutProof.DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.link_flow _ _ _ _ _ _ _ Decoder Link Eval.
 have[_ Contents]:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Next.
 exists valid,r0,r1,flush. split;first exact Control.
 rewrite -Contents /NutProof.DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.mutation.
 case:(~~is_zero(Store.acc 2%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))||flush);first reflexivity.
 rewrite /labels map_cat map_drop.
 have Old:=old_labels _ _ _ _ _ _ _ _ _ Flow.
 unfold labels in Old. rewrite Old.
 case:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.head choices before)(NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.tail choices before)&&valid);last reflexivity.
 by rewrite /= /label /NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record Nat.eqb_refl.
Qed.
Print Assumptions actual_step.
End FrontendDecoderCaptureFIFO.
