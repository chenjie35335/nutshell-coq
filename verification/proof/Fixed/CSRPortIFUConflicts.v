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
From NutFixed Require Import CSRPortPCIBFTrace CSRPortIFUOrdered CSRPortIFUFire CSRPortIFUAlignment
 CSRPortIFUStableHistory CSRPortIFUPop CSRPortPCFetchTrace CSRPortPCFetchFrontier
 CSRPortPCFetchWalk CSRPortPCFetchSuffix CSRPortPCIBFGo.
From NutFixed Require Import CSRPortPCIBFPhase CSRPortPCIntakeSpan.
From NutFixed Require Import CSRPortIFULatest CSRPortPCSelected CSRPortPCSeat CSRPortPCEntry
 CSRPortPCObservedFuture CSRPortPCFuture CSRPortPCResolvedViews CSRPortModeTime.
From NutFixed Require Import CSRPortIFUSuccessor CSRPortIFUForcedBoundary CSRPortIFUWaitPosition
 CSRPortIFUJumpHistory CSRPortIFUControl CSRPortIFURequests CSRPortIFULine CSRPortIFUPredictRoute
 CSRPortPCIBFPorts CSRPortIFUOffsets.
Module CSRPortIFUConflicts.
Import CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortIFUSuccessor.CSRPortIFUSuccessor CSRPortIFUOffsets.CSRPortIFUOffsets.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition forced x past:=
 more x=true /\ deq x=true /\
 region (Store.acc 81779%num x)<>region (Store.acc 81781%num x) /\
 exists post src pre,
 past=post++src::pre /\
 all (fun z=>~~(cold z || clear z)) (post++[::src]) /\
 CSRPortIFUControl.CSRPortIFUControl.issued src=true /\
 CSRPortIFURequests.CSRPortIFURequests.input x=CSRPortIFULine.CSRPortIFULine.line src /\
 CSRPortIFUPredictRoute.CSRPortIFUPredictRoute.use_predict src=true.
Definition duplicate y past:=
 exists x post pre,
 past=post++x::pre /\ jumping x=true /\ deq x=true /\
 Store.acc 81781%num y=Store.acc 81779%num x /\
 put (Store.acc 81781%num y)<>Store.acc 81779%num y.
Definition conflict choices inputs start event prior m:=match m with
 |Idle|Extra=>forced event prior
 |Wait=>CSRPortIFUWaitPosition.CSRPortIFUWaitPosition.failed choices inputs start event prior
 |Jump=>duplicate event prior
 end.
Definition avoided choices inputs:=forall start y x past src pre event prior m,
 window choices inputs start y x past src pre event prior ->
 Store.acc 86762%num event=code m ->
 ~conflict choices inputs start event prior m.
Lemma regular choices inputs result start xs final x past rest m:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 Store.acc 86762%num x=code m ->clear x=false ->CSRPortPCIBFGo.CSRPortPCIBFGo.here m=true ->
 ~forced x past ->more x=true ->deq x=true ->
 region (Store.acc 81779%num x)=region (Store.acc 81781%num x).
Proof.
 move=> Run Stable Init Split Log Mode Clean Here No More Pop.
 apply/eqP. apply/negPn/negP=> /eqP D. apply No.
 exact (conj More (conj Pop (conj D
    (CSRPortIFUForcedBoundary.CSRPortIFUForcedBoundary.obligation _ _ _ _ _ _ _ _ _ _ Run Stable Init Split Log Mode Clean Here More Pop D)))).
Qed.
Theorem derive choices inputs result:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 avoided choices inputs ->applicable choices inputs.
Proof.
 move=> Run Stable No start y x past src pre event prior m Window Mode.
 have Ex:=No _ _ _ _ _ _ _ _ _ Window Mode.
 move:Window=>[xs [final [rest [Init [Split [Log [Owner [wait [Eq [_ [Warm [Clean Fire]]]]]]]]]]]].
 have [q [st [r [Left Old]]]]:=CSRPortIFUSuccessor.CSRPortIFUSuccessor.logged _ _ _ _ _ _ _ _ _ _ _ Split Log Owner.
 rewrite Eq in Old.
 have [p [st0 [r0 [Cut At]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix
   _ _ _ (event::prior) (src::wait) _ _ _ Left Old.
 destruct m.
 - exact (regular _ _ _ _ _ _ _ _ _ Idle Run Stable Init Cut At Mode Clean Logic.eq_refl Ex).
 - exact (regular _ _ _ _ _ _ _ _ _ Extra Run Stable Init Cut At Mode Clean Logic.eq_refl Ex).
 - unfold CSRPortIFUFire.CSRPortIFUFire.fragments.
   apply/eqP. apply/negPn/negP=> /eqP Fail. apply Ex.
   exact (CSRPortIFUWaitPosition.CSRPortIFUWaitPosition.necessary _ _ _ _ _ _ _ _ _ Run Stable Init Cut At Mode Warm Fire Fail).
 unfold CSRPortIFUFire.CSRPortIFUFire.fragments.
 apply/eqP. apply/negPn/negP=> /eqP Fail. apply Ex.
 have [v [post [older [Cut0 [J [Pop [Head [_ Miss]]]]]]]]:=
   CSRPortIFUJumpHistory.CSRPortIFUJumpHistory.necessary _ _ _ Run Stable _ _ _ _ _ _ Init Cut At Mode Warm Fire Fail.
 exists v,post,older. exact (conj Cut0 (conj J (conj Pop (conj Head Miss)))).
Qed.
Print Assumptions derive.
End CSRPortIFUConflicts.
