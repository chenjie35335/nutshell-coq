From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendDecoderOwnerLedger FetchPNPCActualUpdateHistory.
Module FrontendOwnerCaptureReached.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Definition reached choices initial whole(source:H.origin):Prop:=
 forall id capture,source=Some(id,capture) ->E.reached choices initial whole id capture.
Theorem actual_sources choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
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
   + unfold reached,H.advance.
     case:(is_zero(Store.acc 1343%num(A.lane_store(P.actual choices before)))&&is_zero(Store.acc 47254%num(A.lane_store(P.actual choices before)))) ;last by intros;discriminate.
     case:(is_zero(Store.acc 47215%num(A.lane_store(P.actual choices before)))) ;last first.
     { move=>id capture At. inversion At;subst id capture. exact Current. }
     case:(is_zero(Store.acc 47257%num(A.lane_store(P.actual choices before)))) ;[exact Entry|by intros;discriminate].
   + split.
     * move=>enqueue. unfold L.record.
       case:(Nat.eqb enqueue(P.cycle choices before));[exact Entry|exact(Sources enqueue)].
     * move=>owner. unfold G.record.
       case:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before))));first exact(Owners owner).
       case:(Nat.eqb owner(P.cycle choices before));last exact(Owners owner).
       unfold G.selected.
       destruct(origins(to_nat(Store.acc 312%num(A.lane_store(P.actual choices before)))))as[|enqueue second store].
       -- by intros id capture At;discriminate At.
       -- exact(Sources enqueue).
Qed.
Theorem owner_bound choices initial whole current entry last origins items sources owners:
 G.flow choices initial whole current entry last origins items sources owners ->
 forall owner id capture,owners owner=Some(id,capture) ->owner<P.cycle choices current.
Proof.
 move=>Flow. induction Flow as[reset_inputs inputs states view Init Eval|before after entry last origins items sources owners Past IH Link Eval];move=>owner id capture At.
 - discriminate At.
 - have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
   rewrite Cycle. unfold G.record in At.
   case:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices before))))in At.
   + exact(ltn_trans(IH owner id capture At)(ltnSn _)).
   + case Equal:(Nat.eqb owner(P.cycle choices before))in At.
     * apply Nat.eqb_eq in Equal. subst owner. exact(ltnSn _).
     * exact(ltn_trans(IH owner id capture At)(ltnSn _)).
Qed.
Print Assumptions actual_sources.
End FrontendOwnerCaptureReached.
