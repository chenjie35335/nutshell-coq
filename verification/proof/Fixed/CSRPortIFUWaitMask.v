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
Module CSRPortIFUWaitMask.
Import CSRPortPCFIFO.CSRPortPCFIFO CheckerRows.CheckerRows ActualRegisterLane ActualFlatEdgeView
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortIFUPull.CSRPortIFUPull.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCIBFMode.CSRPortPCIBFMode.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Theorem tag m:Store.acc 86762%num x=code m ->here m=true ->clear x=false ->
 special x=true ->routing m x ->deq x=true ->IBF91Cone.bit3 x=true.
Proof.
 move=> Mode Here Clean Cross Route Pop.
 have On:jumping x || special x=true by rewrite Cross orbT.
 have Off:=exclusive (ActualEdgeSnapshot.snap v) m Mode Here Clean On.
 rewrite Route Off /CSRPortIFUPull.CSRPortIFUPull.cross andFb orFb in Pop.
 have Bit:=proj2 (andP Pop).
 have [_ [Idx _]]:=RFJointBits.raw (ActualEdgeSnapshot.snap v) 86928%num 81715%num 3 3 CSRPortIFUPull.CSRPortIFUPull.m86928.
 unfold flag,lane_store in Bit. rewrite Idx in Bit. exact Bit.
Qed.
End Edge.
Print Assumptions tag.
End CSRPortIFUWaitMask.
