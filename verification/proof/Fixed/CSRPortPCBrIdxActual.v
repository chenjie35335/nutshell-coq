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
From NutFixed Require Import TLBExecution RFPortObservation RFPortProduct RFPortJointPCFetch
 DUTFrontendPipelineHistory FrontendPCTransport CSRPortPCBrIdxStore CSRPortPCBrIdxCapture.
From NutFixed Require Import CSRPortPCRegisters CSRPortPCCapture RFPortCSRHistory
 CSRPortPCForecast CSRPortPCForecastTransport CSRPortPCBrIdxFront.
From NutFixed Require Import RFPortJointPCOrigin CSRPortPCBrIdxHistory CSRPortPCBrIdxFields
 CSRPortPCPredFields CSRPortIFUIndexReplay CSRPortIFUIndexSource CSRPortPCIBFPorts
 CSRPortPCIBFForecast CSRPortIFUBranchAdvance EventPortSignals ActualEdgeSnapshot.
From NutFixed Require Import CSRPortPCBrIdxLink CSRPortIFUActualChoice CSRPortIFUBranchDecision CSRPortPCRedirect
 RFPortJointBits CSRPortPCResolved.
Module CSRPortPCBrIdxActual.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortIFUActualChoice.CSRPortIFUActualChoice
 CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFForecast.CSRPortPCIBFForecast.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition resolved (s:Store.t):=
 if flag s 76463%num then put (Store.acc 76528%num s)
 else if ~~is_zero (Store.acc 78351%num s) then put (inc (Store.acc 76034%num s) 4)
 else if ~~is_zero (Store.acc 77895%num s) then put (Store.acc 78443%num s)
 else if ~~is_zero (Store.acc 78459%num s) then put (Store.acc 78442%num s)
 else if flag s 76119%num && flag s 80852%num then
   if ~~flag s 80788%num && flag s 80819%num then
    CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential s
   else put (Store.acc 80789%num s)
 else Store.acc 8406%num s.
Lemma bit a:lsb (extract 0 0 a)=lsb a.
Proof. rewrite -(@low_as_extract 1 a (erefl true)). by case:a=>[|b bs];last rewrite low_cons low0. Qed.
Theorem run choices init start xs final x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (x::past) ->
 Store.acc 8408%num x<>zeros 64 ->
 CSRPortPCRedirect.CSRPortPCRedirect.execute x=CSRPortPCResolved.CSRPortPCResolved.pc (resolved x).
Proof.
 move=> Init Log NZ.
 have Advance:=CSRPortPCBrIdxLink.CSRPortPCBrIdxLink.predicted _ _ _ _ _ _ _ Init Log NZ.
 have [prefix [prev [i [w [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst x.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap w.
 have [_ [A _]]:=RFJointBits.raw Snap 80999%num 76079%num 0 0 CSRPortIFUBranchDecision.CSRPortIFUBranchDecision.m80999.
 have Mark:flag (lane_store w) 80999%num=lsb (Store.acc 76079%num (lane_store w)) by rewrite /flag /lane_store A bit.
 have Next:(if flag (lane_store w) 80999%num then CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential (lane_store w)
    else Store.acc 8406%num (lane_store w))=CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential (lane_store w).
 { rewrite Mark. case E:(lsb _);first reflexivity. exact (Advance E). }
 by rewrite (actual w) /address /alu Next.
Qed.
Print Assumptions run.
End CSRPortPCBrIdxActual.
