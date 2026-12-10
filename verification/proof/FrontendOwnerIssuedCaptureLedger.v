From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendDecoderIssuedCaptureOrder FrontendDecoderOwnerLedger.
Module FrontendOwnerIssuedCaptureLedger.
Module J:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module D:=FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Lemma actual_issue_selected choices initial whole current entry last origins items sources issued id capture:
 L.flow choices initial whole current entry last origins items sources ->
 is_zero(Store.acc 8324%num(A.lane_store(P.actual choices current)))=false ->
 J.selected origins sources(A.lane_store(P.actual choices current))=Some(id,capture) ->
 D.remember(A.lane_store(P.actual choices current))issued(FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids sources items)=issued++[::id].
Proof.
 move=>Flow Issue Selected.
 have[_ Queue]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History Contents]:=L.D.flow_facts _ _ _ _ _ _ Queue.
 have Facts:=L.D.pointer_facts _ _ _ _ _ _ Queue.
 have[enqueue[second[store[At[Earlier Event]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture _ _ _ _ _ origins(P.actual choices current)History Issue.
 unfold J.selected in Selected. rewrite At in Selected.
 have[HB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ Facts.
 have[TB _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ Facts.
 have Different:=DUTQueueIssueNonempty.DUTQueueIssueNonempty.issue_distinct_pointers(P.actual choices current)Facts Issue.
 have[rest Head]:=DUTDecoderFIFOIssuePrefix.DUTDecoderFIFOIssuePrefix.ring_head _ _ origins HB TB Different.
 have Item:items=L.O.InputPacket enqueue second store::rest by rewrite Contents Head At.
 by rewrite /D.remember /D.amount Issue /FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.ids /FrontendDecoderCaptureFIFO.FrontendDecoderCaptureFIFO.labels Item /= /FrontendDecoderCaptureFIFO.FrontendDecoderCaptureFIFO.label Selected /= take0.
Qed.
Theorem actual_prefix choices initial whole current records:
 L.S.execution choices initial whole current records ->
 exists entry last origins items sources owners issued,
 J.flow choices initial whole current entry last origins items sources owners /\
 D.flow choices initial whole current entry last origins items sources issued /\
 forall owner id capture,owners owner=Some(id,capture) ->List.In id issued.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None,None,(fun _=>L.O.Cleared),[::],(fun _=>None),(fun _=>None),[::].
   split;first exact(J.start choices initial whole reset_inputs inputs states view Init Eval).
   split;first exact(D.start choices initial whole reset_inputs inputs states view Init Eval).
   move=>owner id capture At. discriminate At.
 - have[entry[last[origins[items[sources[owners[issued[Owner[Issued Members]]]]]]]]]:=IH.
   eexists; eexists; eexists; eexists; eexists; eexists; eexists.
   split;first exact(J.step choices initial whole before after entry last origins items sources owners Owner Link Eval).
   split;first exact(D.step choices initial whole before after entry last origins items sources issued Issued Link Eval).
   move=>owner id capture At. unfold J.record in At.
   case Active:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before))))in At.
   + unfold D.remember. apply List.in_or_app. left. exact(Members owner id capture At).
   + case Equal:(Nat.eqb owner(P.cycle choices before))in At.
     * have Flow:=J.decoder_flow _ _ _ _ _ _ _ _ _ _ Owner.
       have Next:=actual_issue_selected _ _ _ _ _ _ _ _ _ issued id capture Flow Active At.
       rewrite Next. apply List.in_or_app. right. by left.
     * unfold D.remember. apply List.in_or_app. left. exact(Members owner id capture At).
Qed.
Print Assumptions actual_prefix.
End FrontendOwnerIssuedCaptureLedger.
