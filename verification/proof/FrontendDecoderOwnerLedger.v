From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderIssueSource.
Module FrontendDecoderOwnerLedger.
Module I:=FrontendDecoderIssueSource.FrontendDecoderIssueSource.
Module L:=I.L. Module P:=L.P. Module A:=L.A. Module V:=L.V.
Module X:=EXFunctionHistory.EXFunctionHistory.
Definition selected(origins:nat->L.O.packet_origin)(sources:nat->L.H.origin)(store:Store.t):L.H.origin:=
 match origins(to_nat(Store.acc 312%num store))with
 |L.O.InputPacket enqueue _ _=>sources enqueue|L.O.Cleared=>None end.
Definition record k(store:Store.t)(source:L.H.origin)(owners:nat->L.H.origin)owner:=
 if is_zero(Store.acc 8324%num store)then owners owner
 else if Nat.eqb owner k then source else owners owner.
Inductive flow choices initial whole:P.point choices->L.H.origin->option nat->(nat->L.O.packet_origin)->seq L.O.packet_origin->(nat->L.H.origin)->(nat->L.H.origin)->Prop:=
| start:forall reset_inputs inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::NutCoreModel.lo_module_0]0%num[::]initial inputs false=Some states ->
 flow choices initial whole(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 None None(fun _=>L.O.Cleared)[::](fun _=>None)(fun _=>None)
| step:forall before after entry last origins items sources owners,
 flow choices initial whole before entry last origins items sources owners ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::NutCoreModel.lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 flow choices initial whole after
 (L.H.advance(P.cycle choices before)(A.lane_store(P.actual choices before))entry)
 (L.F.remember(A.lane_store(P.actual choices before))entry last)
 (L.O.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins)
 (QueueSinglePacketFIFO.QueueSinglePacketFIFO.contents(L.D.head choices after)(L.D.tail choices after)
 (L.O.advance(P.cycle choices before)(V.view_types(P.actual choices before))(A.lane_store(P.actual choices before))origins))
 (L.record(P.cycle choices before)entry sources)
 (record(P.cycle choices before)(A.lane_store(P.actual choices before))(selected origins sources(A.lane_store(P.actual choices before)))owners).
Lemma decoder_flow choices initial whole current entry last origins items sources owners:
 flow choices initial whole current entry last origins items sources owners ->
 L.flow choices initial whole current entry last origins items sources.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval].
 - exact(L.start choices initial whole reset_inputs inputs states view Init Eval).
 - exact(L.step choices initial whole before after entry last origins items sources IH Link Eval).
Qed.
Theorem actual_prefix choices initial whole current records:
 L.S.execution choices initial whole current records ->
 exists entry last origins items sources owners,flow choices initial whole current entry last origins items sources owners.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None,None,(fun _=>L.O.Cleared),[::],(fun _=>None),(fun _=>None).
   exact(start choices initial whole reset_inputs inputs states view Init Eval).
 - have[entry[last[origins[items[sources[owners Flow]]]]]]:=IH.
   eexists; eexists; eexists; eexists; eexists; eexists.
   exact(step choices initial whole before after entry last origins items sources owners Flow Link Eval).
Qed.
Theorem owner_source choices initial whole current entry last origins items sources owners:
 flow choices initial whole current entry last origins items sources owners ->
 forall owner issue,P.stores choices current owner=Some issue ->
 exists id capture,owners owner=Some(id,capture) /\ L.W.capture_event choices id capture /\
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture) /\
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num capture).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval];move=>owner issue At.
 - discriminate At.
 - have Decoder:=decoder_flow _ _ _ _ _ _ _ _ _ _ Past.
   have Update:P.stores choices after=X.record_issue(P.cycle choices before)(A.lane_store(P.actual choices before))(P.stores choices before).
   { destruct Link. reflexivity. }
   rewrite Update /X.record_issue in At.
   unfold record.
   case Active:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before))))in At|-*.
   + exact(IH owner issue At).
   + case Equal:(Nat.eqb owner(P.cycle choices before))in At|-*.
     * inversion At;subst issue.
       have[enqueue[second[store[id[capture[Head[Source[Event[Earlier[PC[PNPC Branch]]]]]]]]]]]:=I.actual_issue _ _ _ _ _ _ _ _ _ Decoder Active.
       exists id,capture. unfold selected. rewrite Head Source.
       exact(conj Logic.eq_refl(conj Event(conj PC(conj PNPC Branch)))).
     * exact(IH owner issue At).
Qed.
Print Assumptions owner_source.
End FrontendDecoderOwnerLedger.
