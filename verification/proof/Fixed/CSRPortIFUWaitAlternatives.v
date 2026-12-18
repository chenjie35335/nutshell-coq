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
Module CSRPortIFUWaitAlternatives.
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
Lemma high_only {choices phase previous sample states} (v:edge_view choices phase previous sample states) n:
 Store.acc 86762%num (lane_store v)=code n -> here n=true ->
 special (lane_store v)=true -> lower (lane_store v) ->n=Extra.
Proof.
 move=> Mode Here Cross [a [b B]].
 have C0:jumping (lane_store v) || special (lane_store v)=true by rewrite Cross orbT.
 have O:=CSRPortIFUCrossLatch.CSRPortIFUCrossLatch.offset_six _
   (CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual v) C0.
 have Low:=CSRPortIFUGoCases.CSRPortIFUGoCases.offset_source v n Mode.
 destruct n;try discriminate Here;last reflexivity.
 unfold lane_store in B,O.
 rewrite (proj2 (CSRPortPCIBFOffset.CSRPortPCIBFOffset.effective (ActualEdgeSnapshot.snap v)))
  /CSRPortPCIBFOffset.CSRPortPCIBFOffset.offset /CSRPortPCChoice.CSRPortPCChoice.pick Low B in O. discriminate.
Qed.
Definition predicted x pre:=
 exists post src prior,
 pre=post++src::prior /\
 all (fun z=>~~(cold z || clear z)) (post++[::src]) /\
 CSRPortIFUControl.CSRPortIFUControl.issued src=true /\
 CSRPortIFURequests.CSRPortIFURequests.input x=CSRPortIFULine.CSRPortIFULine.line src /\
 CSRPortIFUPredictRoute.CSRPortIFUPredictRoute.use_predict src=true.
Definition alternatives choices inputs start y past:=
 exists x pre post n,
 past=post++x::pre /\ here n=true /\ Store.acc 86762%num x=code n /\
 cold x=false /\ clear x=false /\ special x=true /\
 Store.acc 86756%num y=put (Store.acc 86767%num x) /\
 (CSRPortIFUHistorical91.CSRPortIFUHistorical91.failed_at choices inputs start x pre \/
  (n=Extra /\ lower x) \/ predicted x pre).
Theorem cases choices inputs result start xs final rest y past:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) ->
 Store.acc 86762%num y=code Wait -> cold y=false ->fire y=true ->
 ~ fragments Wait y ->alternatives choices inputs start y past.
Proof.
 move=> Run Stable Init Split Log Mode Warm Fire Bad.
 have [x [pre [post [n [Eq [Here [Before [W [Clean [E [Word [_ Risk]]]]]]]]]]]]:=
  CSRPortIFUDeferredHistory.CSRPortIFUDeferredHistory.actual _ _ _ _ _ _ _ _ _ Wait
   Run Stable Init Split Log Mode Logic.eq_refl Warm Fire Bad.
 change (special x=true) in E.
 exists x,pre,post,n.
 refine (conj Eq (conj Here (conj Before (conj W (conj Clean (conj E (conj Word _))))))).
 rewrite Eq in Log.
 have [q [st [r [Left Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix _ _ _ (x::pre) (y::post) _ _ _ Split Log.
 unfold CSRPortIFUDeferredHistory.CSRPortIFUDeferredHistory.risk in Risk. cbn iota in Risk.
 case:Risk=>[Stop|[Low|Off]].
 - left. exact (CSRPortIFUHistorical91.CSRPortIFUHistorical91.past_fault
     _ _ _ _ _ _ _ _ _ _ Run Init Left Old Before Here W Clean E Stop).
 - have [p [prev [i [v [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
   subst x. right. left. exact (conj (high_only v n Before Here E Low) Low).
 right. right.
 have Src:=CSRPortIFURequestOwner.CSRPortIFURequestOwner.owner _ _ _ Run Stable _ _ _ _ _ _ Init Left Old (proj2 (andP E)).
 have [p [prev [i [v [Tail _]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 exact (CSRPortIFUForcedOrigin.CSRPortIFUForcedOrigin.origin _ _ _ _ _ _ Tail Src Off).
Qed.
Print Assumptions cases.
End CSRPortIFUWaitAlternatives.
