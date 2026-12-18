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
From NutFixed Require Import CSRPortIFUForce CSRPortIFUBoundaryFacts CSRPortIFUFire.
Module CSRPortIFUForceGate.
Import CheckerRows.CheckerRows ActualRegisterLane ActualFlatEdgeView
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortIFUPull.CSRPortIFUPull.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma ordinary x m:CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.classes x ->
 here m=true ->more x=true ->routing m x ->deq x=true ->flag x 86885%num=true.
Proof.
 move=> [a [b [c [r [u [v [j [t [_ [_ [_ [F [M [S0 J]]]]]]]]]]]]]] H.
 rewrite /more M /routing /CSRPortIFUPull.CSRPortIFUPull.cross /CSRPortIFUPull.CSRPortIFUPull.normal H /flag S0 J.
 move=> More Route Pop.
 have Gate:gate m x=(lsb (Store.acc 86878%num x) || lsb (Store.acc 86885%num x))
  by destruct m;try discriminate H.
 rewrite Gate F in Route.
 have Fire:=proj1 (andP More). rewrite Fire in Route More.
 rewrite Route in Pop. move:More Pop.
 case:(lsb (Store.acc 86885%num x));first by move=> _ _.
 destruct a,b,c,r,u,v;move=> M0 P0;first [discriminate M0|discriminate P0].
Qed.
Theorem forced {choices phase previous sample states} (v:edge_view choices phase previous sample states) m:
 here m=true ->more (lane_store v)=true ->routing m (lane_store v) ->deq (lane_store v)=true ->
 NBitsDef.extract 2 0 (Store.acc 81779%num (lane_store v))=[::false;false;true].
Proof.
 move=> Here More Route Pop.
 exact (CSRPortIFUForce.CSRPortIFUForce.gate v (ordinary _ _
   (CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual v) Here More Route Pop)).
Qed.
Print Assumptions forced.
End CSRPortIFUForceGate.
