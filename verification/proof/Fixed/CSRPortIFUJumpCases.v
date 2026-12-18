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
From NutFixed Require Import CSRPortIFUJumpPosition CSRPortIFUPop.
Module CSRPortIFUJumpCases.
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
Definition crossed y past:=
 exists x pre post,
 past=post++x::pre /\ jumping x=true /\
 Store.acc 86754%num y=put (Store.acc 81779%num x) /\
 ((deq x=false /\ CSRPortIFUJumpPosition.CSRPortIFUJumpPosition.delayed x pre) \/
  (deq x=true /\ Store.acc 81781%num y=Store.acc 81779%num x /\
   put (Store.acc 81781%num y)<>Store.acc 81779%num y)).
Theorem necessary choices inputs result start xs final rest y past:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) ->
 Store.acc 86762%num y=code Jump -> cold y=false ->fire y=true ->
 ~ fragments Jump y ->crossed y past.
Proof.
 move=> Run Stable Init Split Log Mode Warm Fire Bad.
 have [x [pre [post [n [Eq [Here [Before [W [Clean [E [Word [Queue Risk]]]]]]]]]]]]:=
  CSRPortIFUDeferredHistory.CSRPortIFUDeferredHistory.actual _ _ _ _ _ _ _ _ _ Jump
   Run Stable Init Split Log Mode Logic.eq_refl Warm Fire Bad.
 change (jumping x=true) in E.
 change (Store.acc 86754%num y=put (Store.acc 81779%num x)) in Word.
 exists x,pre,post. refine (conj Eq (conj E (conj Word _))).
 case Pop:(deq x);last first.
 - left. split;first reflexivity.
   rewrite Eq in Log.
   have [q [st [r [Left Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix _ _ _ (x::pre) (y::post) _ _ _ Split Log.
   exact (CSRPortIFUJumpPosition.CSRPortIFUJumpPosition.necessary
     _ _ _ _ _ _ _ _ _ _ Run Stable Init Left Old Before Here Clean E Pop).
 right. split;first reflexivity.
 have [p [prev [i [v [_ [Y _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 subst y.
 have Live:=proj1 (CSRPortPCIBFGo.CSRPortPCIBFGo.enabled (ActualEdgeSnapshot.snap v) Fire).
 have Head:=CSRPortIFUOrdered.CSRPortIFUOrdered.head _ _ _ Run Stable _ _ _ _ _ _ Init Split Log Live.
 have Bound:Store.acc 81781%num (lane_store v)=Store.acc 81779%num x.
 { rewrite -Head. unfold queued in Queue. unfold deq in Pop.
   rewrite Queue. cbn [CSRPortIFURequests.CSRPortIFURequests.address].
   by rewrite W Clean Pop. }
 split;first exact Bound. rewrite Bound -Word. exact Bad.
Qed.
Print Assumptions necessary.
End CSRPortIFUJumpCases.
