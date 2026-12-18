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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation CSRPortPCProtocol
 CSRPortPCIBFCells CSRPortPCIBFFlush CSRPortPCIBFMode CSRPortPCIBFBridge CSRPortPCIBFStep
 CSRPortPCClock CSRPortPCIntake CSRPortPCIntakeReplay CSRPortPCIBFPulse CSRPortPCFIFO
 CSRPortPCResolved77 CSRPortPCReplay CSRPortPCObserved.
From NutFixed Require Import CSRPortIFUCrossState CSRPortIFUAlignment CSRPortIFUPop
 CSRPortPCFetchTrace CSRPortPCIBFGo CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUStuck CSRPortPCIBFMode CSRPortPCFetchFrontier.
Module CSRPortIFUHistorical91.
Import CSRPortIFUCrossState.CSRPortIFUCrossState CSRPortPCIBFPulse.CSRPortPCIBFPulse.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFBridge.CSRPortPCIBFBridge CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFGo.CSRPortPCIBFGo.
Definition failed_at choices inputs start x past:=
 exists p prev sample final rest,
 samples inputs=cat p (sample::rest) /\
 RFObservation.logged choices start p prev past /\
 RFObservation.logged choices start (rcons p sample) final (x::past) /\
 ~lo_assert_frontend_ibf_assert_91 choices (F.Cycle (size p)) final.
Theorem past_fault choices inputs result start xs final rest x past m:
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 Store.acc 86762%num x=code m ->here m=true ->
 cold x=false ->clear x=false ->special x=true ->
 CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.deq x=false ->
 failed_at choices inputs start x past.
Proof.
 move=> Run Init Split Log Mode Here Warm Clean Cross No.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [p [prev [i [v [Tail [X [Cut Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 subst x xs. have CX:samples inputs=cat p (i::rest) by rewrite Split -cats1 -catA.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX Eval.
 have Bit:Store.acc 2%num (lane_store v)=[::false].
 { rewrite /cold Reset in Warm. rewrite Reset. by move:Warm;case:(size p==0). }
 have [h [t [b [At _]]]]:=Rep.
 have Route:=CSRPortIFUPop.CSRPortIFUPop.pop v _ _ _ _ Mode Clean At.
 exists p,prev,i,final,rest. refine (conj CX (conj Tail (conj Log _))).
 exact (CSRPortIFUStuck.CSRPortIFUStuck.violation v m Eval Bit Mode Here Cross Route No).
Qed.
Print Assumptions past_fault.
End CSRPortIFUHistorical91.
