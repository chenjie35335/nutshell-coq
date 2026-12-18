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
From NutFixed Require Import CSRPortIFUCrossLatch CSRPortIFUFire CSRPortIFUCrossState
 CSRPortIFUNextRegion CSRPortPCIBFCommands.
Module CSRPortIFUWaitFailure.
Import CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFStep.CSRPortPCIBFStep
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortIFUOffsets.CSRPortIFUOffsets
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortPCIBFResult.CSRPortPCIBFResult
 ActualFlatEdgeView ActualRegisterLane.
Import CSRPortIFUCrossState.CSRPortIFUCrossState CSRPortIFUFire.CSRPortIFUFire.
Definition lower (x:Store.t):=exists a b,NBitsDef.extract 2 0 (Store.acc 81781%num x)=[::a;b;false].
Definition branch (x:Store.t):=Store.acc 81779%num x<>
 CSRPortIFUNextRegion.CSRPortIFUNextRegion.next (Store.acc 81781%num x).
Theorem delayed {choices phase previous sample states} (v:edge_view choices phase previous sample states) m y:
 let x:=lane_store v in
 Store.acc 86762%num x=code m ->here m=true ->
 size (Store.acc 81781%num x)= 39 ->
 clear x=false ->special x=true ->
 latched Wait y=put (CSRPortIFUCrossState.CSRPortIFUCrossState.source Wait x) ->
 (deq x=true -> Store.acc 81781%num y=Store.acc 81779%num x) ->
 ~ fragments Wait y ->
 deq x=false \/ lower x \/ branch x.
Proof.
 move=> x Mode Here Size Clean Special Value Head Bad.
 case Pop:(deq x);last by left.
 right.
 have [a [b [c Off]]]:=CSRPortPCIBFCommands.CSRPortPCIBFCommands.three
  (NBitsDef.extract 2 0 (Store.acc 81781%num x)) (size_extract _ _ _).
 destruct c;last by left;exists a,b.
 right. move=> Same. apply Bad.
 have Cross:jumping x || special x=true by rewrite Special orbT.
 have Eq:=CSRPortIFUCrossLatch.CSRPortIFUCrossLatch.continuation v m a b Mode Here Size Clean Cross Off.
 change (Store.acc 86756%num y=put (Store.acc 86767%num x)) in Value.
 rewrite /fragments Value (Head Pop) Same. exact Eq.
Qed.
Theorem jumping_to x y:
 latched Jump y=put (CSRPortIFUCrossState.CSRPortIFUCrossState.source Jump x) ->
 (deq x=true -> Store.acc 81781%num y=Store.acc 81779%num x) ->
 ~ fragments Jump y ->
 deq x=false \/ put (Store.acc 81781%num y)<>Store.acc 81779%num y.
Proof.
 move=> Value Head Bad. case Pop:(deq x);last by left.
 right. rewrite (Head Pop). move=> Same. apply Bad. exact (Logic.eq_trans Value Same).
Qed.
Print Assumptions delayed.
End CSRPortIFUWaitFailure.
