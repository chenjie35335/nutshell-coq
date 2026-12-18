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
From NutFixed Require Import CSRPortIFUTagOwner CSRPortIFUTagTransport CSRPortIFUForcedOrigin
 CSRPortIFUSequenceTag CSRPortIFUWaitMask CSRPortIFUPop CSRPortPCIBFPulse
 CSRPortPCIBFMode CSRPortPCIBFGo IBF91Cone.
Module CSRPortIFUSequenceProof.
Import CSRPortIFURequestOwner.CSRPortIFURequestOwner CSRPortIFUPredictRoute.CSRPortIFUPredictRoute
 CSRPortIFUOffsets.CSRPortIFUOffsets ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CSRPortIFUControl.CSRPortIFUControl CSRPortIFULine.CSRPortIFULine
 CSRPortIFUPipeOrder.CSRPortIFUPipeOrder CSRPortIFUOrdered.CSRPortIFUOrdered.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortIFURequests.CSRPortIFURequests
 CSRPortIFUChain.CSRPortIFUChain CSRPortIFUTransport.CSRPortIFUTransport.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortIFUForcedOrigin.CSRPortIFUForcedOrigin CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCIBFGo.CSRPortPCIBFGo CSRPortPCIBFPulse.CSRPortPCIBFPulse.
Lemma physical choices start post src pre:
 forall xs final, RFObservation.logged choices start xs final (post++src::pre) ->
 CSRPortIFUSequenceTag.CSRPortIFUSequenceTag.tagged (NBitsDef.extract 3 0 (Store.acc 87086%num src))=true ->
 use_predict src=false.
Proof.
 induction post as [|s post IH];move=> xs final Log Tag;
 have [p [prev [i [v [Tail [Value _]]]]]]:=peel _ _ _ _ _ _ Log.
 - subst src. exact (CSRPortIFUSequenceTag.CSRPortIFUSequenceTag.selected v Tag).
 exact (IH _ _ Tail Tag).
Qed.
Theorem accepted choices inputs result start xs final rest x past m:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 Store.acc 86762%num x=code m ->here m=true ->
 clear x=false ->special x=true ->deq x=true ->
 ~ diverges (input x).
Proof.
 move=> Run Watch Init Split Log Mode Here Clean Cross Pop Diff.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [after [src [before [Cut [No [_ At]]]]]]:=
   CSRPortIFUTagOwner.CSRPortIFUTagOwner.owner _ _ _ Run Watch _ _ _ _ _ _ Init Split Log (proj2 (andP Cross)).
 have [p [prev [i [v [Tail [X _]]]]]]:=peel _ _ _ _ _ _ Log.
 subst x. have [h [t [b [Front _]]]]:=Rep.
 have Route:=CSRPortIFUPop.CSRPortIFUPop.pop v _ _ _ _ Mode Clean Front.
 have Bit:=CSRPortIFUWaitMask.CSRPortIFUWaitMask.tag v m Mode Here Clean Cross Route Pop.
 have A:=f_equal fst At. have B:=f_equal snd At.
 change (input (lane_store v)=line src) in A.
 change (Store.acc 81715%num (lane_store v)=NBitsDef.extract 3 0 (Store.acc 87086%num src)) in B.
 rewrite /IBF91Cone.bit3 B in Bit. rewrite A in Diff. rewrite Cut in Tail.
 have On:=earlier _ _ _ _ _ No Diff _ _ Tail.
 have Off:=physical _ _ after src before _ _ Tail Bit.
 by rewrite On in Off.
Qed.
Print Assumptions accepted.
End CSRPortIFUSequenceProof.
