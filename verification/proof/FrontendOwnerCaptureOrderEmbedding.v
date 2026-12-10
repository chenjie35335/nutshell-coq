From Coq Require Import List ZArith Lia Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendOwnerIssuedCaptureLedger FrontendOwnerCaptureReached.
Module FrontendOwnerCaptureOrderEmbedding.
Module J:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module D:=FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module C:=FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Lemma sorted_before_last(xs:seq nat)last tail:
 StronglySorted Nat.lt((xs++[::last])++tail) ->forall x,List.In x xs ->Nat.lt x last.
Proof.
 induction xs as[|head xs IH];first by cbn;intros.
 move=>Sorted x Member. inversion Sorted as[|h rest TailSorted All];subst h rest.
 destruct Member as[Same|Member].
 - subst x. apply(proj1(List.Forall_forall _ _)All last).
   apply List.in_or_app;left. apply List.in_or_app;right. by left.
 - exact(IH TailSorted x Member).
Qed.
Definition embedding(owners:nat->DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin):Prop:=
 forall owner1 id1 capture1 owner2 id2 capture2,
 owners owner1=Some(id1,capture1) ->owners owner2=Some(id2,capture2) ->
 Nat.lt owner1 owner2 ->Nat.lt id1 id2.
Theorem actual_prefix choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists entry last origins items sources owners issued,
 J.flow choices initial whole current entry last origins items sources owners /\
 D.flow choices initial whole current entry last origins items sources issued /\
 (forall owner id capture,owners owner=Some(id,capture) ->List.In id issued) /\embedding owners.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Past IH Link Eval].
 - exists None,None,(fun _=>DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared),[::],(fun _=>None),(fun _=>None),[::].
   split;first exact(J.start choices initial whole reset_inputs inputs states view Init Eval).
   split;first exact(D.start choices initial whole reset_inputs inputs states view Init Eval).
   split;first by intros owner id capture At;discriminate At.
   by intros owner1 id1 capture1 owner2 id2 capture2 At;discriminate At.
 - have[entry[last[origins[items[sources[owners[issued[Owner[Issued[Members Embedding]]]]]]]]]]:=IH.
   have OwnerNext:=J.step choices initial whole before after entry last origins items sources owners Owner Link Eval.
   have IssuedNext:=D.step choices initial whole before after entry last origins items sources issued Issued Link Eval.
   eexists; eexists; eexists; eexists; eexists; eexists; eexists.
   split;first exact OwnerNext. split;first exact IssuedNext. split.
   + move=>owner id capture At. unfold J.record in At.
     case Active:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before))))in At.
     * unfold D.remember. apply List.in_or_app. left. exact(Members owner id capture At).
     * case Equal:(Nat.eqb owner(P.cycle choices before))in At.
       -- have Flow:=J.decoder_flow _ _ _ _ _ _ _ _ _ _ Owner.
          have Next:=FrontendOwnerIssuedCaptureLedger.FrontendOwnerIssuedCaptureLedger.actual_issue_selected _ _ _ _ _ _ _ _ _ issued id capture Flow Active At.
          rewrite Next. apply List.in_or_app. right. by left.
       -- unfold D.remember. apply List.in_or_app. left. exact(Members owner id capture At).
   + move=>owner1 id1 capture1 owner2 id2 capture2 At1 At2 Less.
     unfold J.record in At1,At2.
     case Active:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before))))in At1,At2;first exact(Embedding _ _ _ _ _ _ At1 At2 Less).
     case Equal1:(Nat.eqb owner1(P.cycle choices before))in At1.
     * apply Nat.eqb_eq in Equal1. subst owner1.
       case Equal2:(Nat.eqb owner2(P.cycle choices before))in At2.
       -- apply Nat.eqb_eq in Equal2. subst owner2. lia.
       -- have Age:=FrontendOwnerCaptureReached.FrontendOwnerCaptureReached.owner_bound _ _ _ _ _ _ _ _ _ _ Owner owner2 id2 capture2 At2.
          have Earlier:=elimT ltP Age. lia.
     * case Equal2:(Nat.eqb owner2(P.cycle choices before))in At2;last exact(Embedding _ _ _ _ _ _ At1 At2 Less).
       apply Nat.eqb_eq in Equal2. subst owner2.
       have Flow:=J.decoder_flow _ _ _ _ _ _ _ _ _ _ Owner.
       have Next:=FrontendOwnerIssuedCaptureLedger.FrontendOwnerIssuedCaptureLedger.actual_issue_selected _ _ _ _ _ _ _ _ _ issued id2 capture2 Flow Active At2.
       have Sorted:=proj1(D.actual_order _ _ _ _ _ _ _ _ _ _ IssuedNext).
       rewrite Next in Sorted.
       exact(sorted_before_last issued id2 _ Sorted id1(Members owner1 id1 capture1 At1)).
Qed.
Print Assumptions actual_prefix.
End FrontendOwnerCaptureOrderEmbedding.
