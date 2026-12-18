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
From NutFixed Require Import CSRPortIFUCrossLatch CSRPortIFUFire CSRPortIFUCrossState
 CSRPortIFUNextRegion CSRPortPCIBFCommands.
From NutFixed Require Import RFPortObservation CSRPortIFUCrossHistory CSRPortIFUWaitFailure CSRPortPCProtocol
 CSRPortIFUStableHistory CSRPortPCFetchTrace CSRPortIFUOrdered CSRPortPCFetchSuffix CSRPortPCFetchWalk.
From NutFixed Require Import CSRPortIFUDeferredHistory CSRPortIFUHistorical91 CSRPortIFUForcedOrigin
 CSRPortIFURequestOwner CSRPortIFURequests CSRPortIFUPredictRoute CSRPortIFUControl CSRPortIFULine
 CSRPortIFUGoCases CSRPortIFUBoundaryFacts CSRPortPCChoice.
From NutFixed Require Import CSRPortIFUHalf CSRPortIFUHalfHistory CSRPortIFUSequenceProof
 CSRPortIFUHalfStep CSRPortIFUAdvance CSRPortIFULower.
Module CSRPortIFUWaitPosition.
Import CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFStep.CSRPortPCIBFStep
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortIFUOffsets.CSRPortIFUOffsets
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortPCIBFResult.CSRPortPCIBFResult
 ActualFlatEdgeView ActualRegisterLane.
Import CSRPortIFUCrossState.CSRPortIFUCrossState CSRPortIFUFire.CSRPortIFUFire.
Import CSRPortIFUWaitFailure.CSRPortIFUWaitFailure LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortIFUHalf.CSRPortIFUHalf.
Lemma upper {choices phase previous sample states} (v:edge_view choices phase previous sample states) n pre:
 let x:=lane_store v in
 Store.acc 86762%num x=code n ->here n=true ->
 ready x pre ->valid x pre ->special x=true ->~branch x ->~lower x.
Proof.
 move=> x Before Here Read Valid E Neg Low.
 have Next:Store.acc 81779%num x=CSRPortIFUNextRegion.CSRPortIFUNextRegion.next (Store.acc 81781%num x).
 { apply/eqP. apply/negPn/negP=> /eqP Contra. exact (Neg Contra). }
 have Both:jumping x || special x=true by rewrite E orbT.
 have O:=CSRPortIFUCrossLatch.CSRPortIFUCrossLatch.offset_six _
   (CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual v) Both.
 rewrite (CSRPortIFUAdvance.CSRPortIFUAdvance.offset_at v n Before) in O.
 have H:=Valid n Before.
 destruct n;try discriminate Here.
 - change (NBitsDef.extract 2 0 (Store.acc 81781%num x)=CSRPortIFULower.CSRPortIFULower.six) in O.
   move:Low=> [a [b L]]. rewrite L in O. discriminate O.
 have Prior:proper Extra CSRPortIFULower.CSRPortIFULower.six pre.
 { move:H=> [Even [A|[A Block]]].
   - change (C.fit (Fuint 3) (Store.acc 86760%num x)=CSRPortIFULower.CSRPortIFULower.six) in O.
     rewrite A in O. discriminate O.
   exact (conj Even (or_intror (conj Logic.eq_refl Block))). }
 exact (stop x pre Read Prior (proj2 (andP E)) Next Low).
Qed.
Definition failed choices inputs start y past:=
 exists x pre post,
 past=post++x::pre /\ special x=true /\ deq x=false /\
 Store.acc 86756%num y=put (Store.acc 86767%num x) /\
 CSRPortIFUHistorical91.CSRPortIFUHistorical91.failed_at choices inputs start x pre.
Theorem necessary choices inputs result start xs final rest y past:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) ->
 Store.acc 86762%num y=code Wait -> cold y=false ->fire y=true ->
 ~ fragments Wait y ->failed choices inputs start y past.
Proof.
 move=> Run Stable Init Split Log Mode Warm Fire Bad.
 have [x [pre [post [n [Eq [Here [Before [W [Clean [E [Word [_ Risk]]]]]]]]]]]]:=
  CSRPortIFUDeferredHistory.CSRPortIFUDeferredHistory.actual _ _ _ _ _ _ _ _ _ Wait
   Run Stable Init Split Log Mode Logic.eq_refl Warm Fire Bad.
 change (special x=true) in E.
 exists x,pre,post. split;first exact Eq.
 rewrite Eq in Log.
 have [q [st [r [Left Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix _ _ _ (x::pre) (y::post) _ _ _ Split Log.
 change (deq x=false \/ lower x \/ branch x) in Risk.
 have No:deq x=false.
 { case Pop:(deq x);last reflexivity.
   have Neg:~branch x:=CSRPortIFUSequenceProof.CSRPortIFUSequenceProof.accepted
      _ _ _ _ _ _ _ _ _ _ Run Stable Init Left Old Before Here Clean E Pop.
   have Valid:=CSRPortIFUHalfHistory.CSRPortIFUHalfHistory.retained _ _ _ Run Stable _ _ Init _ _ _ _ Left Old W.
   have Read:=CSRPortIFUHalfHistory.CSRPortIFUHalfHistory.ready_at _ _ _ Run Stable _ _ _ _ _ _ Init Left Old.
   have [p [prev [i [v [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
   subst x. exfalso. case:Risk=>[Stop|[Low|Off]].
   - by rewrite Pop in Stop.
   - exact (upper v n pre Before Here Read Valid E Neg Low).
   exact (Neg Off). }
 exact (conj E (conj No (conj Word (CSRPortIFUHistorical91.CSRPortIFUHistorical91.past_fault
     _ _ _ _ _ _ _ _ _ _ Run Init Left Old Before Here W Clean E No)))).
Qed.
Print Assumptions necessary.
End CSRPortIFUWaitPosition.
