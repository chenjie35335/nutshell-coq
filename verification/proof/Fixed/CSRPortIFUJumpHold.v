From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortPCIntakeSpan CSRPortPCResolved CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCFIFO
 CSRPortPCIBFPhase CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFStep CSRPortPCIntake.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUOffsets CSRPortIFURequests
 CSRPortIFUCursor CSRPortPCFetchFrontier CSRPortIFUPull CSRPortPCIBFBridge.
From NutFixed Require Import CSRPortIFUAlignment.
From NutFixed Require Import CSRPortIFUPipeOrder CSRPortIFUHalf.
Module CSRPortIFUJumpHold.
Import CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFStep.CSRPortPCIBFStep
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortIFUOffsets.CSRPortIFUOffsets
 CSRPortIFURequests.CSRPortIFURequests CSRPortPCIBFBridge.CSRPortPCIBFBridge
 ActualFlatEdgeView ActualRegisterLane.
Import CSRPortIFUAlignment.CSRPortIFUAlignment.
Import CSRPortIFUHalf.CSRPortIFUHalf.
Definition moved y past:=
 exists x post pre,
 past=post++x::pre /\ jumping x=true /\ deq x=true /\
 address past=Store.acc 81779%num x /\ Store.acc 86754%num y=put (address past).
Definition retained y past:=
 exists p q tail,requests past=(p,q)::tail /\ Store.acc 86754%num y=put q.
Definition valid y past:=Store.acc 86762%num y=code Jump ->moved y past \/ retained y past.
Lemma reset y past:Store.acc 86762%num y=code Idle ->valid y past.
Proof. move=> Eq;rewrite /valid Eq. discriminate. Qed.
Lemma shift x past p q tail:
 safe x past ->deq x=false ->requests past=(p,q)::tail ->
 exists rest,requests (x::past)=(p,q)::rest.
Proof.
 move=> [Warm [Clean _]] No H. unfold deq in No.
 cbn [requests]. rewrite Warm Clean /CSRPortIFUPipeOrder.CSRPortIFUPipeOrder.tick H No.
 by eexists.
Qed.
Lemma onset x past y:safe x past ->jumping x=true ->
 Store.acc 86754%num y=put (Store.acc 81779%num x) ->moved y (x::past) \/ retained y (x::past).
Proof.
 move=> Good J Save. case D:(deq x).
 - left. exists x,[::],past. have A:=pop _ _ Good D.
   refine (conj Logic.eq_refl (conj J (conj D (conj A _)))). by rewrite A.
 right. have [tail H]:=proj2 (proj2 (proj2 Good) (proj2 (andP J))).
 unfold input in H.
 have [rest Eq]:=shift _ _ _ _ _ Good D H.
 exists (Store.acc 81781%num x),(Store.acc 81779%num x),rest. exact (conj Eq Save).
Qed.
Lemma delay x past y:safe x past ->deq x=false ->valid x past ->Store.acc 86762%num x=code Jump ->
 Store.acc 86754%num y=put (Store.acc 86754%num x) ->moved y (x::past) \/ retained y (x::past).
Proof.
 move=> Good No Prior Code Save.
 case:(Prior Code)=>[[z [post [pre [Cut [J [D [A H]]]]]]]|[p [q [tail [Old H]]]]].
 - left. exists z,(x::post),pre. split;first by rewrite Cut.
   split;first exact J. split;first exact D. rewrite (proj1 (keep _ _ Good No)).
   split;first exact A. by rewrite Save H /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 right. have [rest Eq]:=shift _ _ _ _ _ Good No Old.
 exists p,q,rest. split;first exact Eq.
 by rewrite Save H /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem advance x y past m:
 safe x past ->valid x past ->Store.acc 86762%num x=code m ->
 transfer m x y ->routing m x ->valid y (x::past).
Proof.
 move=> Good Old Mode [Next [_ [_ Target]]] Route New.
 have Same:=distinguish _ _ (Logic.eq_trans (Logic.eq_sym Next) New).
 case Here:(here m).
 - have E:evolve m x=ordinary x m by destruct m;try discriminate.
   rewrite E /ordinary in Same. case J:(jumping x).
   + apply (onset _ _ _ Good J). rewrite Target.
     by destruct m;try discriminate Here;rewrite /save_target J.
   rewrite J in Same. by destruct m;try discriminate Here;case:(special x) Same;case:(more x);case:(finish x).
 destruct m;try discriminate Here.
 - by rewrite /evolve in Same;case:(fire x) Same.
 have F:fire x=false by move:Same;rewrite /evolve;case:(fire x).
 have D:deq x=false by rewrite Route F /CSRPortIFUPull.CSRPortIFUPull.cross.
 exact (delay _ _ _ Good D Old Mode Target).
Qed.
Print Assumptions advance.
End CSRPortIFUJumpHold.
