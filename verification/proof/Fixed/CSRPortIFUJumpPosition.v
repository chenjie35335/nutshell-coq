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
From NutFixed Require Import CSRPortIFUBranchTag CSRPortIFUBoundaryFacts CSRPortIFUPull CSRPortIFUAlignment RFPortJointBits.
Module CSRPortIFUJumpPosition.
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
Lemma jumping_bits {choices phase previous sample states} (v:edge_view choices phase previous sample states) m:
 let x:=lane_store v in
 here m=true -> jumping x=true ->CSRPortIFUAlignment.CSRPortIFUAlignment.routing m x ->
 deq x=false ->IBF91Cone.bit2 x=true /\ IBF91Cone.bit3 x=false.
Proof.
 move=> x Here J Route Pop. have [Tag Live]:=andP J. split.
 - have [a [b [c [r [u [w [j [t [_ [_ [Word [_ [_ [_ K]]]]]]]]]]]]]]:=
     CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual v.
   rewrite /x /IBF91Cone.bit2 Word. rewrite /x K in Tag.
   change (~~a && b && c && ~~r && j=true) in Tag. exact (proj2 (andP Tag)).
 have [_ [Idx _]]:=RFJointBits.raw (ActualEdgeSnapshot.snap v) 86928%num 81715%num 3 3 CSRPortIFUPull.CSRPortIFUPull.m86928.
 rewrite /CSRPortIFUAlignment.CSRPortIFUAlignment.routing /CSRPortIFUPull.CSRPortIFUPull.cross
   /CSRPortIFUPull.CSRPortIFUPull.normal /CSRPortIFUPull.CSRPortIFUPull.flag Here Tag Live orbT in Route.
 change (CSRPortIFUAlignment.CSRPortIFUAlignment.deq x=false) in Pop.
 rewrite Pop in Route.
 have Bit:lsb (Store.acc 86928%num x)=IBF91Cone.bit3 x:=f_equal lsb Idx.
 rewrite -Bit. case D:(lsb (Store.acc 86928%num x));last reflexivity.
 rewrite D in Route. by case:(fire x && CSRPortIFUPull.CSRPortIFUPull.gate m x) Route.
Qed.
Lemma physical choices start post src pre:
 forall xs final, RFObservation.logged choices start xs final (post++src::pre) ->
 CSRPortIFUBranchTag.CSRPortIFUBranchTag.high (NBitsDef.extract 3 0 (Store.acc 87086%num src))=true ->
 CSRPortIFUSequenceTag.CSRPortIFUSequenceTag.tagged (NBitsDef.extract 3 0 (Store.acc 87086%num src))=false ->
 is_zero (Store.acc 87032%num src)=false.
Proof.
 induction post as [|s post IH];move=> xs final Log J Tag;
 have [p [prev [i [v [Tail [Value _]]]]]]:=peel _ _ _ _ _ _ Log.
 - subst src. exact (CSRPortIFUBranchTag.CSRPortIFUBranchTag.suspended v J Tag).
 exact (IH _ _ Tail J Tag).
Qed.
Definition delayed x past:=
 exists post src pre,
 past=post++src::pre /\ all (fun z=>~~(cold z || clear z)) (post++[::src]) /\
 issued src=true /\ input x=line src /\ is_zero (Store.acc 87032%num src)=false.
Theorem necessary choices inputs result start xs final rest x past m:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 Store.acc 86762%num x=code m ->here m=true ->
 clear x=false ->jumping x=true ->deq x=false ->
 delayed x past.
Proof.
 move=> Run Watch Init Split Log Mode Here Clean Cross Pop.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [after [src [before [Cut [No [On At]]]]]]:=
   CSRPortIFUTagOwner.CSRPortIFUTagOwner.owner _ _ _ Run Watch _ _ _ _ _ _ Init Split Log (proj2 (andP Cross)).
 have [p [prev [i [v [Tail [X _]]]]]]:=peel _ _ _ _ _ _ Log.
 subst x. have [h [t [b [Front _]]]]:=Rep.
 have Route:=CSRPortIFUPop.CSRPortIFUPop.pop v _ _ _ _ Mode Clean Front.
 have [J Bit]:=jumping_bits v m Here Cross Route Pop.
 have A:=f_equal fst At. have B:=f_equal snd At.
 change (input (lane_store v)=line src) in A.
 change (Store.acc 81715%num (lane_store v)=NBitsDef.extract 3 0 (Store.acc 87086%num src)) in B.
 rewrite /IBF91Cone.bit3 B in Bit. rewrite /IBF91Cone.bit2 B in J.
 rewrite Cut in Tail.
 exists after,src,before. exact (conj Cut (conj No (conj On (conj A (physical _ _ after src before _ _ Tail J Bit))))).
Qed.
Print Assumptions necessary.
End CSRPortIFUJumpPosition.
