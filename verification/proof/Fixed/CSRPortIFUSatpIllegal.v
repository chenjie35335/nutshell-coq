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
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUJumpTypes CSRPortIFUFlags.
From NutFixed Require Import EventPortVector CSRPortData CSRPortTrapPulse CSRPortVectorBits CSRPortIdleWiring.
Module CSRPortIFUSatpIllegal.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortData.CSRPortData CSRPortVectorBits.CSRPortVectorBits EventPortVector.EventPortVector.
Lemma flagged s:active s 78525%num=true ->foldr orb false (vector (fields s))=true.
Proof.
 move=>I;rewrite /fields I; by case:(active s 76029%num);case:(active s 76028%num).
Qed.
Theorem raised {choices phase states st te} (snap:S.snapshot choices phase states st te) :
 let s:=C.current_values st in
 Store.acc 8409%num s=[::true] -> Store.acc 8351%num s=[::false] ->
 active s 78525%num=true -> active s 77895%num=true.
Proof.
 move=> s V K I.
 have P:=CSRPortTrapPulse.CSRPortTrapPulse.pulse snap.
 change (active s 77895%num=((CSRPortTrapPulse.CSRPortTrapPulse.sync s || CSRPortTrapPulse.CSRPortTrapPulse.irq s) && active s 75994%num)) in P.
 unfold s in P,V,K,I |- *.
 rewrite P (CSRPortIdleWiring.CSRPortIdleWiring.n75994 snap) (CSRPortIdleWiring.CSRPortIdleWiring.n75993 snap)
   (CSRPortIdleWiring.CSRPortIdleWiring.n76497 snap) /CSRPortTrapPulse.CSRPortTrapPulse.sync (pack snap) (flagged _ I).
 by rewrite /active V K.
Qed.
Print Assumptions raised.
End CSRPortIFUSatpIllegal.
