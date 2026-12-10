From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderOwnerLedger FrontendDecoderIssueSource DUTDecoderFIFOIssuePrefix FrontendDecoderPacketSources DUTDecoderFIFOIssueStep.
Module FrontendDecoderOriginFIFO.
Module B:=FrontendDecoderPacketSources.FrontendDecoderPacketSources.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module K:=DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module D:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.

Definition label(sources:nat->H.origin)(packet:O.packet_origin):H.origin:=
 match packet with O.Cleared=>None|O.InputPacket enqueue _ _=>sources enqueue end.
Definition labels sources items:=map(label sources)items.
Lemma old_labels choices initial whole current entry last origins items sources:
 L.flow choices initial whole current entry last origins items sources ->
 labels(L.record(P.cycle choices current)entry sources)items=labels sources items.
Proof.
 move=>Flow. have[_ Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History Contents]:=D.flow_facts _ _ _ _ _ _ Decoder.
 unfold labels. apply List.map_ext_in. move=>packet Member.
 rewrite Contents /QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents in Member.
 apply List.in_map_iff in Member. destruct Member as[i[At Bound]]. subst packet.
 have Position:(Nat.modulo(D.tail choices current+i)4)<4.
 { apply/ltP. apply Nat.mod_upper_bound. discriminate. }
 case Packet:(origins(Nat.modulo(D.tail choices current+i)4))=>[|enqueue second store];first reflexivity.
 have[Earlier _]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History _ enqueue second store Position Packet.
 have Different:Nat.eqb enqueue(P.cycle choices current)=false.
 { apply Nat.eqb_neq. move=>Same. rewrite Same ltnn in Earlier. discriminate Earlier. }
 by rewrite /label /L.record Different.
Qed.
Theorem actual_step choices initial whole before after entry last origins items sources:
 L.flow choices initial whole before entry last origins items sources ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 exists valid r0 r1 flush,
 DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.control_view(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))
 (D.head choices before)(D.tail choices before)valid false r0 r1 flush /\
 labels(L.record(P.cycle choices before)entry sources)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(D.head choices after)(D.tail choices after)
 (O.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins))=
 if ~~is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))||flush then[::]else
 drop(if is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before)))then 0 else 1)(labels sources items)++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(D.head choices before)(D.tail choices before)&&valid
 then[::entry]else[::]).
Proof.
 move=>Flow Link Eval. have[_ Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have[valid[r0[r1[flush[Control Next]]]]]:=K.link_flow _ _ _ _ _ _ _ Decoder Link Eval.
 have[_ Contents]:=D.flow_facts _ _ _ _ _ _ Next.
 exists valid,r0,r1,flush. split;first exact Control.
 rewrite -Contents /K.mutation.
 case:(~~is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))||flush);first reflexivity.
 rewrite /labels map_cat map_drop.
 have Old:=old_labels _ _ _ _ _ _ _ _ _ Flow.
 unfold labels in Old. rewrite Old.
 case:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(D.head choices before)(D.tail choices before)&&valid);last reflexivity.
 by rewrite /= /label /L.record Nat.eqb_refl.
Qed.
Theorem actual_issue_prefix choices initial whole current entry last origins items sources:
 L.flow choices initial whole current entry last origins items sources ->
 take(if is_zero(Store.acc 8324%num(A.lane_store(P.actual choices current)))then 0 else 1)(labels sources items)=
 if is_zero(Store.acc 8324%num(A.lane_store(P.actual choices current)))then[::]
 else[::FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected origins sources(A.lane_store(P.actual choices current))].
Proof.
 move=>Flow. case Issue:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices current))));first by rewrite take0.
 have[enqueue[second[store[id[capture[At[Source[Event Other]]]]]]]]:=FrontendDecoderIssueSource.FrontendDecoderIssueSource.actual_issue _ _ _ _ _ _ _ _ _ Flow Issue.
 have[_ Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History Contents]:=D.flow_facts _ _ _ _ _ _ Decoder.
 have Facts:=D.pointer_facts _ _ _ _ _ _ Decoder.
 have[HB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
 have[TB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ Facts.
 have Different:=DUTQueueIssueNonempty.DUTQueueIssueNonempty.issue_distinct_pointers(P.actual choices current)Facts Issue.
 have[rest Front]:=DUTDecoderFIFOIssuePrefix.DUTDecoderFIFOIssuePrefix.ring_head _ _ origins HB TB Different.
 have Item:items=O.InputPacket enqueue second store::rest by rewrite Contents Front At.
 by rewrite/labels Item /= /label /FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected At Source /= take0.
Qed.
Print Assumptions actual_issue_prefix.
Print Assumptions actual_step.
End FrontendDecoderOriginFIFO.
