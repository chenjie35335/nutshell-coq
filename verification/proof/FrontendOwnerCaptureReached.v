From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendDecoderOwnerLedger FetchPNPCActualUpdateHistory.
Module FrontendOwnerCaptureReached.






Definition reached choices initial whole(source:DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin):Prop:=
 forall id capture,source=Some(id,capture) ->DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id capture.
Theorem actual_sources choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 reached choices initial whole entry /\
 (forall enqueue,reached choices initial whole(sources enqueue)) /\
 (forall owner,reached choices initial whole(owners owner)).
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval].
 - split;first by intros id capture At;discriminate At.
   split;by intros pos id capture At;discriminate At.
 - destruct IH as[Entry[Sources Owners]].
   have Current:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.link_before_reached choices initial whole before after Link.
   split.
   + unfold reached,DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance.
     case:(is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))&&is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))) ;last by intros;discriminate.
     case:(is_zero(Store.acc 47215%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))) ;last first.
     { move=>id capture At. inversion At;subst id capture. exact Current. }
     case:(is_zero(Store.acc 47257%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))) ;[exact Entry|by intros;discriminate].
   + split.
     * move=>enqueue. unfold FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.record.
       case:(Nat.eqb enqueue(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before));[exact Entry|exact(Sources enqueue)].
     * move=>owner. unfold FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record.
       case:(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));first exact(Owners owner).
       case:(Nat.eqb owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before));last exact(Owners owner).
       unfold FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.selected.
       destruct(origins(to_nat(Store.acc 312%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))))as[|enqueue second store].
       -- by intros id capture At;discriminate At.
       -- exact(Sources enqueue).
Qed.
Theorem owner_bound choices initial whole current entry last origins items sources owners:
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 forall owner id capture,owners owner=Some(id,capture) ->owner<EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval];move=>owner id capture At.
 - discriminate At.
 - have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
   rewrite Cycle. unfold FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.record in At.
   case:(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in At.
   + exact(ltn_trans(IH owner id capture At)(ltnSn _)).
   + case Equal:(Nat.eqb owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before))in At.
     * apply Nat.eqb_eq in Equal. subst owner. exact(ltnSn _).
     * exact(ltn_trans(IH owner id capture At)(ltnSn _)).
Qed.
Print Assumptions actual_sources.
End FrontendOwnerCaptureReached.
