From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderOwnerLedger FrontendDecoderEnqueueSource DUTQueueFunctionOriginIssue DUTFrontendPipelineInputRoute.
Module FrontendDecoderOwnerWordSource.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module N:=FrontendDecoderEnqueueSource.FrontendDecoderEnqueueSource.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module D:=DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.
Module CF:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.
Module Q:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Module C:=LoCircuit.LoCircuit.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module X:=EXFunctionHistory.EXFunctionHistory.
Definition word_sources(origins:nat->O.packet_origin)(sources:nat->H.origin):Prop:=
 forall position enqueue second store,position<4 ->origins position=O.InputPacket enqueue second store ->
 second=false /\exists id capture,sources enqueue=Some(id,capture) /\
 Store.acc 3388%num store=C.fit(Fuint 64)(Store.acc 47213%num capture).
Theorem packet_words choices initial whole current entry last origins items sources:
 L.flow choices initial whole current entry last origins items sources ->word_sources origins sources.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources Past IH Link Eval].
 - move=>position enqueue second store Bound At. discriminate At.
 - move=>position enqueue second store Bound At.
   have[Front Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Past.
   have[History _]:=D.flow_facts _ _ _ _ _ _ Decoder.
   unfold O.advance in At.
   case Select:(Q.select position(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before)))in At.
   + have[First[id[capture[Source Word]]]]:=IH position enqueue second store Bound At.
     have[Earlier _]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History position enqueue second store Bound At.
     have Different:Nat.eqb enqueue(P.cycle choices before)=false.
     { apply Nat.eqb_neq. move=>Same. rewrite Same ltnn in Earlier. discriminate Earlier. }
     split;first exact First. exists id,capture. unfold L.record. rewrite Different. exact(conj Source Word).
   + discriminate At.
   + inversion At;subst enqueue second store.
     have[id[capture[Entry Rest]]]:=N.selected_entry _ _ _ _ _ _ _ _ _ position Past Select.
     have[Pipeline _]:=CF.flow_facts _ _ _ _ _ _ Front.
     have[_ Word]:=H.history_correspondence _ _ _ _ Pipeline _(V.view_root(P.actual choices before)).
     split;first reflexivity. exists id,capture. split.
     * unfold L.record. by rewrite Nat.eqb_refl.
     * rewrite(DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.input_word(P.actual choices before))(Word id capture Entry)Fit.fit_idempotent. reflexivity.
   + exfalso. exact(DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.history_view_never_input1 _ _ _ _ _ _ (P.actual choices before)History position Select).
Qed.
Theorem issue_word choices initial whole current entry last origins items sources:
 L.flow choices initial whole current entry last origins items sources ->
 is_zero(Store.acc 8324%num(A.lane_store(P.actual choices current)))=false ->
 exists id capture,G.selected origins sources(A.lane_store(P.actual choices current))=Some(id,capture) /\
 Store.acc 8378%num(A.lane_store(P.actual choices current))=C.fit(Fuint 64)(Store.acc 47213%num capture).
Proof.
 move=>Flow Active.
 have[_ Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History _]:=D.flow_facts _ _ _ _ _ _ Decoder.
 have[enqueue[second[store[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture _ _ _ _ _ origins(P.actual choices current)History Active.
 have[Packets[slot[Bound[Index Fields]]]]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state _ _ _ _ History _(V.view_root(P.actual choices current)).
 have IndexNat:to_nat(Store.acc 312%num(A.lane_store(P.actual choices current)))=slot by rewrite Index;exact(@to_nat_from_nat_bounded 2 slot Bound).
 rewrite IndexNat in At.
 have[First[id[capture[Source Word]]]]:=packet_words _ _ _ _ _ _ _ _ _ Flow slot enqueue second store Bound At.
 subst second. exists id,capture. split.
 - by rewrite/G.selected IndexNat At Source.
 - rewrite(Fields 0(DUTQueuePacketOriginIssue.DUTQueuePacketOriginIssue.field_member 0(erefl true)))(Packets slot 0 Bound(erefl true))At.
   change(C.fit(Fuint 64)(C.fit(Fuint 64)(Store.acc 3388%num store))=C.fit(Fuint 64)(Store.acc 47213%num capture)).
   by rewrite Word !Fit.fit_idempotent.
Qed.
(* Word and PC use the same G.flow owners map; no second existential history
   and no equality inferred merely from equal PC values. *)
Theorem owner_word choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
 forall owner issue,P.stores choices current owner=Some issue ->
 exists id capture,owners owner=Some(id,capture) /\
 Store.acc 8378%num issue=C.fit(Fuint 64)(Store.acc 47213%num capture).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval];move=>owner issue At.
 - discriminate At.
 - have Decoder:=G.decoder_flow _ _ _ _ _ _ _ _ _ _ Past.
   have Update:P.stores choices after=X.record_issue(P.cycle choices before)(A.lane_store(P.actual choices before))(P.stores choices before) by destruct Link;reflexivity.
   rewrite Update /X.record_issue in At. unfold G.record.
   case Active:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before))))in At|-*.
   + exact(IH owner issue At).
   + case Equal:(Nat.eqb owner(P.cycle choices before))in At|-*.
     * inversion At;subst issue. exact(issue_word _ _ _ _ _ _ _ _ _ Decoder Active).
     * exact(IH owner issue At).
Qed.
End FrontendDecoderOwnerWordSource.
