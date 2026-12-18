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
Module CSRPortIFUCrossState.
Import CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFStep.CSRPortPCIBFStep
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortIFUOffsets.CSRPortIFUOffsets
 CSRPortIFURequests.CSRPortIFURequests CSRPortPCIBFBridge.CSRPortPCIBFBridge
 ActualFlatEdgeView ActualRegisterLane.
Import CSRPortIFUAlignment.CSRPortIFUAlignment.
Definition source m x:=if m is Wait then Store.acc 86767%num x else Store.acc 81779%num x.
Definition latched m x:=if m is Wait then Store.acc 86756%num x else Store.acc 86754%num x.
Definition event m x:=if m is Wait then special x else jumping x.
Definition stored m x past:=
 exists z pre post n,
 past=post++z::pre /\
 here n=true /\ Store.acc 86762%num z=code n /\
 cold z=false /\ clear z=false /\ event m z=true /\
 latched m x=put (source m z) /\ queued past=queued (z::pre).
Definition remembered x past:=forall m, Store.acc 86762%num x=code m -> here m=false ->stored m x past.
Lemma reset y past:Store.acc 86762%num y=code Idle -> remembered y past.
Proof.
 move=> I m M. have D:=distinguish _ _ (Logic.eq_trans (Logic.eq_sym M) I).
 subst m. discriminate.
Qed.
Lemma delay x y past m:
 cold x=false -> clear x=false -> fire x=false -> here m=false ->
 routing m x -> latched m y=put (latched m x) ->stored m x past ->stored m y (x::past).
Proof.
 move=> Warm Clean No Late Route Hold [z [pre [post [n [Eq [Here [Mode [W [C0 [Ev [Value End]]]]]]]]]]].
 exists z,pre,(x::post),n.
 split;first by rewrite Eq.
 refine (conj Here (conj Mode (conj W (conj C0 (conj Ev (conj _ _)))))).
 - by rewrite Hold Value /put ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have Pop:deq x=false.
 { by rewrite Route No /CSRPortIFUPull.CSRPortIFUPull.cross /CSRPortIFUPull.CSRPortIFUPull.normal Late. }
 unfold deq in Pop. rewrite /queued. cbn [CSRPortIFURequests.CSRPortIFURequests.address].
 by rewrite Warm Clean Pop.
Qed.
Lemma advance x y past m:
 cold x=false ->clear x=false ->remembered x past ->
 Store.acc 86762%num x=code m ->
 transfer m x y ->routing m x ->remembered y (x::past).
Proof.
 move=> W C0 Old Mode [Next [_ [Saved Target]]] Route k New.
 have Same:=distinguish _ _ (Logic.eq_trans (Logic.eq_sym New) Next). subst k.
 case Here:(here m).
 - have E:evolve m x=ordinary x m by destruct m;try discriminate.
   rewrite E /ordinary. case J:(jumping x).
   + move=> _. exists x,past,[::],m.
     refine (conj Logic.eq_refl (conj Here (conj Mode (conj W (conj C0 (conj J (conj _ Logic.eq_refl))))))).
     by rewrite /latched /source Target; destruct m;try discriminate;rewrite /save_target J.
   case S0:(special x).
   + move=> _. exists x,past,[::],m.
     refine (conj Logic.eq_refl (conj Here (conj Mode (conj W (conj C0 (conj S0 (conj _ Logic.eq_refl))))))).
     by rewrite /latched /source Saved; destruct m;try discriminate;rewrite /save J S0.
   by case:(more x);case:(finish x);rewrite ?Here.
 case Fire:(fire x).
 - by destruct m;try discriminate;rewrite /evolve Fire.
 have E:evolve m x=m by destruct m;try discriminate;rewrite /evolve Fire.
 rewrite E. move=> _.
 refine (delay x y past m W C0 Fire Here Route _ (Old m Mode Here)).
 destruct m;try discriminate Here;[exact Saved|exact Target].
Qed.
Print Assumptions advance.
End CSRPortIFUCrossState.
