From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderPacketSources DUTDecoderFIFOIssueStep.
Module FrontendDecoderCaptureFIFO.
Module B:=FrontendDecoderPacketSources.FrontendDecoderPacketSources.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module K:=DUTDecoderFIFOIssueStep.DUTDecoderFIFOIssueStep.
Definition label(sources:nat->L.H.origin)(packet:L.O.packet_origin):option nat:=
 match packet with L.O.Cleared=>None|L.O.InputPacket enqueue _ _=>option_map fst(sources enqueue)end.
Definition labels sources items:=map(label sources)items.
Lemma old_labels choices initial whole current entry last origins items sources:
 L.flow choices initial whole current entry last origins items sources ->
 labels(L.record(P.cycle choices current)entry sources)items=labels sources items.
Proof.
 move=>Flow. have[_ Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History Contents]:=L.D.flow_facts _ _ _ _ _ _ Decoder.
 unfold labels. apply List.map_ext_in. move=>packet Member.
 rewrite Contents /QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents in Member.
 apply List.in_map_iff in Member. destruct Member as[i[At Bound]]. subst packet.
 have Position:(Nat.modulo(L.D.tail choices current+i)4)<4.
 { apply/ltP. apply Nat.mod_upper_bound. discriminate. }
 case Packet:(origins(Nat.modulo(L.D.tail choices current+i)4))=>[|enqueue second store];first reflexivity.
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
 (L.D.head choices before)(L.D.tail choices before)valid false r0 r1 flush /\
 labels(L.record(P.cycle choices before)entry sources)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(L.D.head choices after)(L.D.tail choices after)
 (L.O.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins))=
 if ~~is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))||flush then[::]else
 drop(if is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before)))then 0 else 1)(labels sources items)++
 (if QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(L.D.head choices before)(L.D.tail choices before)&&valid
 then[::option_map fst entry]else[::]).
Proof.
 move=>Flow Link Eval. have[_ Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have[valid[r0[r1[flush[Control Next]]]]]:=K.link_flow _ _ _ _ _ _ _ Decoder Link Eval.
 have[_ Contents]:=L.D.flow_facts _ _ _ _ _ _ Next.
 exists valid,r0,r1,flush. split;first exact Control.
 rewrite -Contents /K.mutation.
 case:(~~is_zero(Store.acc 2%num(A.lane_store(P.actual choices before)))||flush);first reflexivity.
 rewrite /labels map_cat map_drop.
 have Old:=old_labels _ _ _ _ _ _ _ _ _ Flow.
 unfold labels in Old. rewrite Old.
 case:(QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(L.D.head choices before)(L.D.tail choices before)&&valid);last reflexivity.
 by rewrite /= /label /L.record Nat.eqb_refl.
Qed.
Print Assumptions actual_step.
End FrontendDecoderCaptureFIFO.
