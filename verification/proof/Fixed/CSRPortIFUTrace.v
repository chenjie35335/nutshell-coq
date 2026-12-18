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
 CSRPortPCClock CSRPortPCFIFO CSRPortPCResolved77 CSRPortPCFetchWalk CSRPortPCFetchResponse CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortPCFetchTrace CSRPortPCFetchSuffix CSRPortPCIBFBridge.
From NutFixed Require Import CSRPortPCFetchUsed CSRPortIFUSource.
Module CSRPortIFUTrace.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortPCFetchWalk.CSRPortPCFetchWalk CSRPortPCFetchUsed.CSRPortPCFetchUsed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem source choices inputs result start xs final x past rest :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 CSRPortPCIBFBridge.CSRPortPCIBFBridge.need x=true ->
 exists later earlier tail pref before sample after
 (v:edge_view choices (F.Cycle (size pref)) before sample after),
 past=cat later (lane_store v::earlier) /\
 pending past=lane_store v::tail /\
 ProtocolRun.execute choices start pref before /\
 R.eval_module choices (F.Cycle (size pref)) 1 [::lo_module_0] 0%num [::] before sample false=Some after /\
 cold (lane_store v)=false /\ clear (lane_store v)=false /\ enq (lane_store v)=true /\
 CSRPortIFUSource.CSRPortIFUSource.request choices start pref (input x).
Proof.
 move=> Run Init Split Log Need.
 have [later [earlier [tail [pref [before [i [st [v [Past [Head [Trace [Eval [Warm [Clean [Accepted [Valid Line]]]]]]]]]]]]]]]]:=
   CSRPortPCFetchUsed.CSRPortPCFetchUsed.observed _ _ _ _ _ _ _ _ _ Run Init Split Log Need.
 exists later,earlier,tail,pref,before,i,st,v.
 split;first exact Past. split;first exact Head. split;first exact Trace. split;first exact Eval.
 split;first exact Warm. split;first exact Clean. split;first exact Accepted.
 rewrite Line. exact (CSRPortIFUSource.CSRPortIFUSource.delivered _ _ _ _ _ _ _ _ v Init Trace Valid).
Qed.
Print Assumptions source.
End CSRPortIFUTrace.
