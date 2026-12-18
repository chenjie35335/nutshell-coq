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
Module CSRPortIFUForcedOrigin.
Import CSRPortIFURequestOwner.CSRPortIFURequestOwner CSRPortIFUPredictRoute.CSRPortIFUPredictRoute
 CSRPortIFUOffsets.CSRPortIFUOffsets ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CSRPortIFUControl.CSRPortIFUControl CSRPortIFULine.CSRPortIFULine
 CSRPortIFUPipeOrder.CSRPortIFUPipeOrder CSRPortIFUOrdered.CSRPortIFUOrdered.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortIFURequests.CSRPortIFURequests
 CSRPortIFUChain.CSRPortIFUChain CSRPortIFUTransport.CSRPortIFUTransport.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma route_seq (x:Store.t):
 sequential x=CSRPortIFUNextRegion.CSRPortIFUNextRegion.next (Store.acc 87051%num x).
Proof.
 rewrite /sequential /CSRPortPCIBFPorts.CSRPortPCIBFPorts.put fit_uint_low
  /CSRPortIFUNextRegion.CSRPortIFUNextRegion.next /CSRPortIFUNextRegion.CSRPortIFUNextRegion.delta.
 by case:(is_zero _).
Qed.
Definition mismatch (packet:bits*bits):=NBitsDef.extract 2 0 packet.2=[::false;false;true] /\
 region packet.2<>region packet.1.
Definition diverges (packet:bits*bits):=packet.2<>CSRPortIFUNextRegion.CSRPortIFUNextRegion.next packet.1.
Lemma forced packet:mismatch packet ->diverges packet.
Proof.
 move=> [Offset Bad] Eq.
 rewrite Eq in Offset Bad.
 have Bound:=CSRPortIFURegionBound.CSRPortIFURegionBound.forced _ Offset.
 apply Bad. rewrite Bound /region. change (high 36 (low 39 (low 39 packet.1))=high 36 (low 39 packet.1)).
 by rewrite (low_low _ (leqnn 39)).
Qed.
Lemma direct {choices phase previous sample states} (v:edge_view choices phase previous sample states):
 clear (lane_store v)=false -> diverges (line (lane_store v)) ->
 use_predict (lane_store v)=true.
Proof.
 move=> Clean Diff. case On:(use_predict (lane_store v));first reflexivity.
 have Route:=CSRPortIFUPredictRoute.CSRPortIFUPredictRoute.prediction v Clean On.
 rewrite route_seq in Route.
 rewrite (CSRPortIFUCursor.CSRPortIFUCursor.record v) /diverges in Diff. cbn [fst snd] in Diff. rewrite Route in Diff.
 exfalso. apply Diff.
 rewrite /CSRPortIFUCursor.CSRPortIFUCursor.current /CSRPortIFUCursor.CSRPortIFUCursor.fit fit_uint_low.
 exact (Logic.eq_sym (CSRPortIFURegionBound.CSRPortIFURegionBound.modular _)).
Qed.
Lemma earlier choices start post src pre:
 all (fun z=>~~(cold z || clear z)) (post++[::src]) ->
 diverges (line src) ->
 forall xs final, RFObservation.logged choices start xs final (post++src::pre) ->
 use_predict src=true.
Proof.
 move=> No Diff. induction post as [|s post IH];move=> xs final Log;
 have [p [prev [i [v [Tail [Value _]]]]]]:=peel _ _ _ _ _ _ Log.
 - subst src. refine (direct v _ Diff). cbn [cat all] in No.
   have N:=proj1 (andP No). rewrite negb_or in N. exact (negbTE (proj2 (andP N))).
 exact (IH (proj2 (andP No)) _ _ Tail).
Qed.
Theorem origin choices start xs final past packet:
 RFObservation.logged choices start xs final past ->
 CSRPortIFURequestOwner.CSRPortIFURequestOwner.source past packet ->diverges packet ->
 exists post src pre,
 past=post++src::pre /\
 all (fun z=>~~(cold z || clear z)) (post++[::src]) /\
 issued src=true /\ packet=line src /\ use_predict src=true.
Proof.
 move=> Log [post [src [pre [Cut [No [On At]]]]]] Off.
 subst past packet. exists post,src,pre.
 exact (conj Logic.eq_refl (conj No (conj On (conj Logic.eq_refl (earlier _ _ _ _ _ No Off _ _ Log))))).
Qed.
Theorem miss choices start xs final past packet:
 RFObservation.logged choices start xs final past ->
 CSRPortIFURequestOwner.CSRPortIFURequestOwner.source past packet ->mismatch packet ->
 exists post src pre,
 past=post++src::pre /\
 all (fun z=>~~(cold z || clear z)) (post++[::src]) /\
 issued src=true /\ packet=line src /\ use_predict src=true.
Proof.
 move=> Log Owner Off. exact (origin _ _ _ _ _ _ Log Owner (forced _ Off)).
Qed.
Print Assumptions origin.
Print Assumptions miss.
End CSRPortIFUForcedOrigin.
