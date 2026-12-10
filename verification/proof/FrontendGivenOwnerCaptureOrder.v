From Coq Require Import List ZArith Lia Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendOwnerCaptureOrderEmbedding.
Module FrontendGivenOwnerCaptureOrder.
Module E:=FrontendOwnerCaptureOrderEmbedding.FrontendOwnerCaptureOrderEmbedding.
Module J:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module D:=FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module C:=FrontendDecoderCaptureOrder.FrontendDecoderCaptureOrder.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Notation sorted_before_last:=E.sorted_before_last.
Theorem given_flow choices initial whole current entry last origins items sources owners:
 J.flow choices initial whole current entry last origins items sources owners ->
 exists issued,D.flow choices initial whole current entry last origins items sources issued /\
 (forall owner id capture,owners owner=Some(id,capture) ->List.In id issued) /\E.embedding owners.
Proof.
 move=>Owner. induction Owner as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Owner IH Link Eval].
 - exists[::]. split;first exact(D.start choices initial whole reset_inputs inputs states view Init Eval).
   split;first by intros owner id capture At;discriminate At.
   by intros owner1 id1 capture1 owner2 id2 capture2 At;discriminate At.
 - have[issued[Issued[Members Embedding]]]:=IH.
   have IssuedNext:=D.step choices initial whole before after entry last origins items sources issued Issued Link Eval.
   eexists. split;first exact IssuedNext. split.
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
Print Assumptions given_flow.
End FrontendGivenOwnerCaptureOrder.
