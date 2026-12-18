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
From NutFixed Require Import CSRPortIFUAlignment CSRPortIFUGoCases CSRPortIFUAddress
 CSRPortPCIBFResult CSRPortPCIBFForecast CSRPortPCIBFOffset.
From NutFixed Require Import CSRPortIFUBoundaryFacts CSRPortPCIBFRegister IBF91Cone RFPortJointBits.
From NutFixed Require Import CSRPortIFULower CSRPortIFUPipeOrder CSRPortIFUNextRegion.
From NutFixed Require Import CSRPortIFUHalf CSRPortIFUForceWhen CSRPortIFUForceGate CSRPortIFUAdvance CSRPortIFUCrossLatch.
Module CSRPortIFUHalfStep.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane CSRPortPCFIFO.CSRPortPCFIFO
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortIFURequests.CSRPortIFURequests
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortIFULower.CSRPortIFULower
 CSRPortIFUHalf.CSRPortIFUHalf CSRPortIFUAdvance.CSRPortIFUAdvance
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFStep.CSRPortPCIBFStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition sequential x:=special x=true ->deq x=true ->
 Store.acc 81779%num x=CSRPortIFUNextRegion.CSRPortIFUNextRegion.next (Store.acc 81781%num x).
Lemma hold x past m q:safe x past ->deq x=false ->proper m q past ->
 proper m (C.fit (Fuint 3) q) (x::past).
Proof.
 move=> Good Off Prior. have [A B]:=keep _ _ Good Off.
 destruct m;try exact I.
 - move:Prior=> [Even [->|[-> Guard]]];rewrite /proper A;split;try exact Even.
   + by left.
   + right. split;first reflexivity. by move=> L;apply B;apply Guard.
 - by rewrite /proper A.
Qed.
Lemma by_six q:q=six ->lsb q=false. Proof. by move=> ->. Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Variables (m:mode) (past:seq Store.t).
Hypothesis Mode:Store.acc 86762%num x=code m.
Hypothesis Good:safe x past.
Hypothesis Route:routing m x.
Hypothesis Prior:proper m (Store.acc 86760%num x) past.
Lemma from_here:here m=true ->entering x=true ->lsb (used v m)=false ->
 lsb (address past)=false.
Proof.
 move=> H Live At. destruct m;try discriminate H.
 - rewrite (proj1 (proj2 (proj2 Good) Live)).
   change (lsb (NBitsDef.extract 2 0 (Store.acc 81781%num x))=false) in At.
   rewrite -(@low_as_extract 3 _ (Logic.eq_refl true)) in At. by destruct (Store.acc 81781%num x).
 exact (proj1 Prior).
Qed.
Lemma cross_low:here m=true ->special x=true ->lsb (address past)=false /\
 (NBitsDef.extract 2 0 (Store.acc 81781%num x)=six \/proper Extra six past).
Proof.
 move=> Here Cross.
 have Both:jumping x || special x=true by rewrite Cross orbT.
 have O:=CSRPortIFUCrossLatch.CSRPortIFUCrossLatch.offset_six _
   (CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual v) Both.
 rewrite (offset_at v m Mode) in O. split.
 - exact (from_here Here (proj2 (andP Cross)) (by_six _ O)).
 destruct m;try discriminate Here;first by left.
 right. move:Prior=>[Even [Q|[Q Rest]]].
 - rewrite /used Q in O. discriminate O.
 exact (conj Even (or_intror (conj Logic.eq_refl Rest))).
Qed.
Lemma pushed:here m=true ->more x=true ->
 proper Extra (C.fit (Fuint 3) (CSRPortPCIBFOffset.CSRPortPCIBFOffset.advance x)) (x::past).
Proof.
 move=> Here More.
 have Live:=proj1 (enabled snap (proj1 (andP More))).
 have Shape:=classified v m Mode More.
 have At:lsb (used v m)=false by case:Shape=>[[-> _]|[[-> _]|[-> _]]].
 have Even:=from_here Here Live At.
 case Pop:(deq x).
 - have PN:=CSRPortIFUForceGate.CSRPortIFUForceGate.forced v m Here More Route Pop.
   rewrite /proper (pop _ _ Good Pop). split.
   + exact (CSRPortIFULower.CSRPortIFULower.head _ (or_intror (or_introl PN))).
   have N:half (Store.acc 81779%num x)->blocked (x::past).
   { move=> L. exact (False_ind _ (CSRPortIFULower.CSRPortIFULower.high _ PN L)). }
   case:Shape=>[[A ->]|[[A ->]|[A ->]]];first by left.
   + exact (or_intror (conj Logic.eq_refl N)).
   exact (or_intror (conj Logic.eq_refl N)).
 have [Eq _]:=keep _ _ Good Pop. rewrite /proper Eq. split;first exact Even.
 case:Shape=>[[A ->]|[[A ->]|[A ->]]];first by left.
 - right. split;first reflexivity. move=> L.
   destruct m;try discriminate Here.
   + rewrite (proj1 (proj2 (proj2 Good) Live)) in L. exact (False_ind _ (CSRPortIFULower.CSRPortIFULower.high _ A L)).
   move:Prior=> [_ [Q|[Q _]]];rewrite /used Q in A;discriminate A.
 right. split;first reflexivity. move=> L.
 apply (CSRPortIFUHalf.CSRPortIFUHalf.save x past Good Pop Live). move=> F.
 have E:=CSRPortIFUForceWhen.CSRPortIFUForceWhen.forced v m Here Route
   (Logic.eq_trans (offset_at v m Mode) A) More F.
 by rewrite Pop in E.
Qed.
Lemma ordinary_step:here m=true ->sequential x ->
 proper (ordinary x m)
 (C.fit (Fuint 3) (if more x then CSRPortPCIBFOffset.CSRPortPCIBFOffset.advance x else Store.acc 86760%num x)) (x::past).
Proof.
 move=> Here Seq. unfold ordinary.
 case J:(jumping x);first exact I.
 case W:(special x).
 - have [Even _]:=cross_low Here W.
   change (lsb (address (x::past))=false).
   case D:(deq x).
   + rewrite (pop _ _ Good D) (Seq W D) CSRPortIFULower.CSRPortIFULower.even.
     by rewrite -(proj1 (proj2 (proj2 Good) (proj2 (andP W)))).
   by rewrite (proj1 (keep _ _ Good D)).
 case M:(more x);first exact (pushed Here M).
 case F:(finish x);first exact I.
 have Off:fire x=false.
 { case E:(fire x);last reflexivity.
   have Branch:=CSRPortIFUGoCases.CSRPortIFUGoCases.ordinary v m Mode Here (proj1 (proj2 Good)) E.
   by rewrite F M in Branch;case:Branch=> [[B _]|[_ B]]. }
 exact (hold _ _ _ _ Good (pop_off _ _ Route Off J W) Prior).
Qed.
Theorem step y:(here m=true ->sequential x) ->transfer m x y ->valid y (x::past).
Proof.
 move=> Seq [Next [Tag _]] n Eq.
 have N:n=evolve m x.
 { have D:=Logic.eq_trans (Logic.eq_sym Eq) Next.
   by destruct n,(evolve m x);try discriminate D. }
 rewrite N Tag.
 case Here:(here m).
 - have H:=ordinary_step Here (Seq Here). destruct m;try discriminate Here;exact H.
 destruct m;try discriminate Here.
 - have D:deq x=false by rewrite Route /CSRPortIFUPull.CSRPortIFUPull.cross;case:(fire x).
   have A:=proj1 (keep _ _ Good D).
   cbn [evolve tag]. case F:(fire x).
   + rewrite /proper A. exact (conj Prior (or_introl Logic.eq_refl)).
   by rewrite /proper A.
 cbn [evolve]. by case:(fire x).
Qed.
End Edge.
Print Assumptions step.
End CSRPortIFUHalfStep.
