From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendDecoderOwnerLedger DUTQueuePacketOriginWitness.
Module FrontendDecoderOwnerCaptureAge.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=G.L. Module P:=L.P. Module A:=L.A.
(* Chronology is derived from the real queue origin and issue update.
   No caller supplies an owner/source ordering premise. *)
Theorem source_age choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
 forall owner id capture,owners owner=Some(id,capture) ->
 id<owner /\ L.W.capture_event choices id capture.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval];move=>owner id capture At.
 - discriminate At.
 - unfold G.record in At.
   case Active:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before))))in At.
   + exact(IH owner id capture At).
   + case Equal:(Nat.eqb owner(P.cycle choices before))in At.
     * apply Nat.eqb_eq in Equal. subst owner.
       have Decoder:=G.decoder_flow _ _ _ _ _ _ _ _ _ _ Past.
       have[enqueue[second[store[source_id[source_capture[Head[Source[Event[Earlier Rest]]]]]]]]]:=G.I.actual_issue _ _ _ _ _ _ _ _ _ Decoder Active.
       unfold G.selected in At. rewrite Head Source in At.
       inversion At;subst id capture.
       have[_ Queue]:=L.histories _ _ _ _ _ _ _ _ _ Decoder.
       have[History _]:=L.D.flow_facts _ _ _ _ _ _ Queue.
       have Facts:=L.D.pointer_facts _ _ _ _ _ _ Queue.
       have Bound:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_bound _ Facts.
       have[Enqueued _]:=DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.input_origin_has_actual_capture _ _ _ _ History _ enqueue second store Bound Head.
       split;last exact Event. exact(ltn_trans Earlier Enqueued).
     * exact(IH owner id capture At).
Qed.
Print Assumptions source_age.
End FrontendDecoderOwnerCaptureAge.
