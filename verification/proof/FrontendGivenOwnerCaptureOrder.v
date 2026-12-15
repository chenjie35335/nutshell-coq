From Coq Require Import List ZArith Lia Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require FrontendOwnerCaptureOrderEmbedding.
Module FrontendGivenOwnerCaptureOrder.







Notation sorted_before_last:=FrontendOwnerCaptureOrderEmbedding.FrontendOwnerCaptureOrderEmbedding.sorted_before_last.
Theorem given_flow choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 exists issued,FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.flow choices initial whole current entry last origins items sources issued /\
 (forall owner id capture,owners owner=Some(id,capture) ->List.In id issued) /\FrontendOwnerCaptureOrderEmbedding.FrontendOwnerCaptureOrderEmbedding.embedding owners.
Proof.
 move=>Owner. induction Owner as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Owner IH Link Eval].
 - exists[::]. split;first exact(FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.start choices initial whole reset_inputs inputs states view Init Eval).
   split;first by intros owner id capture At;discriminate At.
   by intros owner1 id1 capture1 owner2 id2 capture2 At;discriminate At.
 - have[issued[Issued[Members Embedding]]]:=IH.
   have IssuedNext:=FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.step choices initial whole before after entry last origins items sources issued Issued Link Eval.
   eexists. split;first exact IssuedNext. split.
   + move=>owner id capture At. unfold FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record in At.
     case Active:(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in At.
     * unfold FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.remember. apply List.in_or_app. left. exact(Members owner id capture At).
     * case Equal:(Nat.eqb owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At.
       -- have Flow:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.decoder_flow _ _ _ _ _ _ _ _ _ _ Owner.
          have Next:=FrontendOwnerIssuedCaptureLedger.FrontendOwnerIssuedCaptureLedger.actual_issue_selected _ _ _ _ _ _ _ _ _ issued id capture Flow Active At.
          rewrite Next. apply List.in_or_app. right. by left.
       -- unfold FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.remember. apply List.in_or_app. left. exact(Members owner id capture At).
   + move=>owner1 id1 capture1 owner2 id2 capture2 At1 At2 Less.
     unfold FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record in At1,At2.
     case Active:(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in At1,At2;first exact(Embedding _ _ _ _ _ _ At1 At2 Less).
     case Equal1:(Nat.eqb owner1(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At1.
     * apply Nat.eqb_eq in Equal1. subst owner1.
       case Equal2:(Nat.eqb owner2(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At2.
       -- apply Nat.eqb_eq in Equal2. subst owner2. lia.
       -- have Age:=FrontendOwnerCaptureReached.FrontendOwnerCaptureReached.owner_bound _ _ _ _ _ _ _ _ _ _ Owner owner2 id2 capture2 At2.
          have Earlier:=elimT ltP Age. lia.
     * case Equal2:(Nat.eqb owner2(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At2;last exact(Embedding _ _ _ _ _ _ At1 At2 Less).
       apply Nat.eqb_eq in Equal2. subst owner2.
       have Flow:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.decoder_flow _ _ _ _ _ _ _ _ _ _ Owner.
       have Next:=FrontendOwnerIssuedCaptureLedger.FrontendOwnerIssuedCaptureLedger.actual_issue_selected _ _ _ _ _ _ _ _ _ issued id2 capture2 Flow Active At2.
       have Sorted:=proj1(FrontendDecoderIssuedCaptureOrder.FrontendDecoderIssuedCaptureOrder.actual_order _ _ _ _ _ _ _ _ _ _ IssuedNext).
       rewrite Next in Sorted.
       exact(sorted_before_last issued id2 _ Sorted id1(Members owner1 id1 capture1 At1)).
Qed.
Print Assumptions given_flow.
End FrontendGivenOwnerCaptureOrder.
