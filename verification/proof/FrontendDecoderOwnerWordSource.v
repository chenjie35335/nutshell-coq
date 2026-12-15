From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderOwnerLedger FrontendDecoderEnqueueSource DUTQueueFunctionOriginIssue DUTFrontendPipelineInputRoute.
Module FrontendDecoderOwnerWordSource.














Definition word_sources(origins:nat->NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin)(sources:nat->NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin):Prop:=
 forall position enqueue second store,position<4 ->origins position=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue second store ->
 second=false /\exists id capture,sources enqueue=Some(id,capture) /\
 Store.acc 3388%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 47213%num capture).
Theorem packet_words choices initial whole current entry last origins items sources:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->word_sources origins sources.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources Past IH Link Eval].
 - move=>position enqueue second store Bound At. discriminate At.
 - move=>position enqueue second store Bound At.
   have[Front Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Past.
   have[History _]:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Decoder.
   unfold NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance in At.
   case Select:(NutProof.QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))in At.
   + have[First[id[capture[Source Word]]]]:=IH position enqueue second store Bound At.
     have[Earlier _]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History position enqueue second store Bound At.
     have Different:Nat.eqb enqueue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)=false.
     { apply Nat.eqb_neq. move=>Same. rewrite Same ltnn in Earlier. discriminate Earlier. }
     split;first exact First. exists id,capture. unfold NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record. rewrite Different. exact(conj Source Word).
   + discriminate At.
   + inversion At;subst enqueue second store.
     have[id[capture[Entry Rest]]]:=NutProof.FrontendDecoderEnqueueSource.FrontendDecoderEnqueueSource.selected_entry _ _ _ _ _ _ _ _ _ position Past Select.
     have[Pipeline _]:=NutProof.FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Front.
     have[_ Word]:=NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history_correspondence _ _ _ _ Pipeline _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
     split;first reflexivity. exists id,capture. split.
     * unfold NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record. by rewrite Nat.eqb_refl.
     * rewrite(DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_word(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(Word id capture Entry)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
   + exfalso. exact(DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.history_view_never_input1 _ _ _ _ _ _ (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)History position Select).
Qed.
Theorem issue_word choices initial whole current entry last origins items sources:
 NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.flow choices initial whole current entry last origins items sources ->
 is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists id capture,NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected origins sources(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Some(id,capture) /\
 Store.acc 8378%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 47213%num capture).
Proof.
 move=>Flow Active.
 have[_ Decoder]:=NutProof.FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History _]:=NutProof.DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.flow_facts _ _ _ _ _ _ Decoder.
 have[enqueue[second[store[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture _ _ _ _ _ origins(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)History Active.
 have[Packets[slot[Bound[Index Fields]]]]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state _ _ _ _ History _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 have IndexNat:to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=slot by rewrite Index;exact(@to_nat_from_nat_bounded 2 slot Bound).
 rewrite IndexNat in At.
 have[First[id[capture[Source Word]]]]:=packet_words _ _ _ _ _ _ _ _ _ Flow slot enqueue second store Bound At.
 subst second. exists id,capture. split.
 - by rewrite/NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected IndexNat At Source.
 - rewrite(Fields 0(DUTQueuePacketOriginIssue.DUTQueuePacketOriginIssue.field_member 0(erefl true)))(Packets slot 0 Bound(erefl true))At.
   change(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num store))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 47213%num capture)).
   by rewrite Word !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
(* Word and PC use the same G.flow owners map; no second existential history
   and no equality inferred merely from equal PC values. *)
Theorem owner_word choices initial whole current entry last origins items sources owners:
 NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 forall owner issue,NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->
 exists id capture,owners owner=Some(id,capture) /\
 Store.acc 8378%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 47213%num capture).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval];move=>owner issue At.
 - discriminate At.
 - have Decoder:=NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.decoder_flow _ _ _ _ _ _ _ _ _ _ Past.
   have Update:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices after=NutProof.EXFunctionHistory.EXFunctionHistory.record_issue(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before) by destruct Link;reflexivity.
   rewrite Update /NutProof.EXFunctionHistory.EXFunctionHistory.record_issue in At. unfold NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record.
   case Active:(is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in At|-*.
   + exact(IH owner issue At).
   + case Equal:(Nat.eqb owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At|-*.
     * inversion At;subst issue. exact(issue_word _ _ _ _ _ _ _ _ _ Decoder Active).
     * exact(IH owner issue At).
Qed.
End FrontendDecoderOwnerWordSource.
