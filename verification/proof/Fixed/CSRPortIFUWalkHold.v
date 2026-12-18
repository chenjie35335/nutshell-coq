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
From NutFixed Require Import CSRPortModeRegisters CSRPortModeLogic CSRPortModeDriver CSRPortData
 CSRPortIFUWalkGate CSRPortIFUWalkMux.
Module CSRPortIFUWalkHold.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortModeLogic.CSRPortModeLogic CSRPortModeRegisters.CSRPortModeRegisters CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Theorem hold:
 is_zero (Store.acc 1297%num x)=true -> Store.acc 8367%num x=from_nat 3 1 ->
 is_zero (Store.acc 77895%num x)=true ->
 Store.acc 76599%num y=C.fit (Fuint 64) (Store.acc 76599%num x) /\
 Store.acc 76658%num y=C.fit (Fuint 2) (Store.acc 76658%num x).
Proof.
 move=> Warm Unit Silent.
 have [Reset [A [B [D [E G]]]]]:=CSRPortIFUWalkGate.CSRPortIFUWalkGate.gates v Warm Unit.
 split;first exact (CSRPortIFUWalkMux.CSRPortIFUWalkMux.preserve v w Reset Silent A B D E G).
 have Step:=carry w Dut _ (view_root v). cbn [reg] in Step.
 rewrite (CSRPortModeDriver.CSRPortModeDriver.dut_next v) in Step.
 rewrite /dut /active Reset Silent A B D in Step.
 exact Step.
Qed.
End Pair.
Print Assumptions hold.
End CSRPortIFUWalkHold.
