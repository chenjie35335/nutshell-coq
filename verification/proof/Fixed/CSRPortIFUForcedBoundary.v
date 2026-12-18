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
From NutFixed Require Import CSRPortIFURequests CSRPortIFUStableHistory CSRPortIFUChain CSRPortIFUTransport
 CSRPortIFUCacheBridge CSRPortIFUValidCell CSRPortIFUCachePulse CSRPortIFUSequence
 CSRPortPCFetchTrace CSRPortPCFetchSuffix CSRPortPCIBFBridge.
From NutFixed Require Import CSRPortIFUOrdered CSRPortIFUControl CSRPortIFULine CSRPortIFUPipeOrder.
From NutFixed Require Import CSRPortIFURequestOwner CSRPortIFUCursor CSRPortIFUOffsets
 CSRPortIFUPredictRoute CSRPortIFUNextRegion CSRPortIFURegionBound.
From NutFixed Require Import CSRPortIFUPop CSRPortIFUAlignment CSRPortIFUForceGate CSRPortIFUForcedOrigin
 CSRPortPCIBFMode CSRPortPCIBFGo CSRPortPCIBFPulse.
Module CSRPortIFUForcedBoundary.
Import CSRPortIFURequestOwner.CSRPortIFURequestOwner CSRPortIFUPredictRoute.CSRPortIFUPredictRoute
 CSRPortIFUOffsets.CSRPortIFUOffsets ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CSRPortIFUControl.CSRPortIFUControl CSRPortIFULine.CSRPortIFULine
 CSRPortIFUPipeOrder.CSRPortIFUPipeOrder CSRPortIFUOrdered.CSRPortIFUOrdered.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortIFURequests.CSRPortIFURequests
 CSRPortIFUChain.CSRPortIFUChain CSRPortIFUTransport.CSRPortIFUTransport.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem obligation choices inputs result start xs final x past rest m:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 Store.acc 86762%num x=CSRPortPCIBFMode.CSRPortPCIBFMode.code m ->
 clear x=false ->CSRPortPCIBFGo.CSRPortPCIBFGo.here m=true ->
 CSRPortPCIBFPulse.CSRPortPCIBFPulse.more x=true -> deq x=true ->
 region (Store.acc 81779%num x)<>region (Store.acc 81781%num x) ->
 exists post src pre,
 past=post++src::pre /\
 all (fun z=>~~(cold z || clear z)) (post++[::src]) /\
 issued src=true /\ input x=line src /\ use_predict src=true.
Proof.
 move=> Run Stable Init Split Log Mode Clean Here More Pop Bad.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [p [prev [i [v [Tail [X _]]]]]]:=peel _ _ _ _ _ _ Log. subst x.
 have [h [t [b [Pos _]]]]:=Rep.
 have Route:=CSRPortIFUPop.CSRPortIFUPop.pop v _ _ _ _ Mode Clean Pos.
 have Offset:=CSRPortIFUForceGate.CSRPortIFUForceGate.forced v m Here More Route Pop.
 have Active:=CSRPortIFURequests.CSRPortIFURequests.pop_live v _ Rep Pop.
 have Src:=CSRPortIFURequestOwner.CSRPortIFURequestOwner.owner _ _ _ Run Stable _ _ _ _ _ _ Init Split Log Active.
 exact (CSRPortIFUForcedOrigin.CSRPortIFUForcedOrigin.miss _ _ _ _ _ _ Tail Src (conj Offset Bad)).
Qed.
Print Assumptions obligation.
End CSRPortIFUForcedBoundary.
