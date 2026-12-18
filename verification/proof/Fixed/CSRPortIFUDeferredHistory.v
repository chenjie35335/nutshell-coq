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
Module CSRPortIFUDeferredHistory.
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
Definition risk m x y:=
 deq x=false \/
 if m is Wait then lower x \/ branch x
 else put (Store.acc 81781%num y)<>Store.acc 81779%num y.
Definition delayed_case m y past:=
 exists x pre post n,
 past=post++x::pre /\ here n=true /\ Store.acc 86762%num x=code n /\
 cold x=false /\ clear x=false /\ event m x=true /\
 latched m y=put (CSRPortIFUCrossState.CSRPortIFUCrossState.source m x) /\
 queued past=queued (x::pre) /\ risk m x y.
Theorem actual choices inputs result start xs final rest y past m:
 generated_lo_run choices inputs=Some result ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) ->
 Store.acc 86762%num y=code m ->here m=false ->cold y=false ->fire y=true ->
 ~ fragments m y ->delayed_case m y past.
Proof.
 move=> Run Stable Init Split Log Mode Late Warm Fire Bad.
 have Record:=CSRPortIFUCrossHistory.CSRPortIFUCrossHistory.retained _ _ _ Run _ _ Init _ _ _ _ Split Log Warm.
 have [x [pre [post [n [Eq [Here [Before [W [Clean [E [Word Queue]]]]]]]]]]]:=Record m Mode Late.
 exists x,pre,post,n.
 refine (conj Eq (conj Here (conj Before (conj W (conj Clean (conj E (conj Word (conj Queue _)))))))).
 have [p [prev [i [v [Tail [Y [P _]]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 subst y.
 have Live:=proj1 (CSRPortPCIBFGo.CSRPortPCIBFGo.enabled (ActualEdgeSnapshot.snap v) Fire).
 have Head:=CSRPortIFUOrdered.CSRPortIFUOrdered.head _ _ _ Run Stable _ _ _ _ _ _ Init Split Log Live.
 have Pop:deq x=true ->Store.acc 81781%num (lane_store v)=Store.acc 81779%num x.
 { move=> Hit. rewrite -Head. unfold queued in Queue. unfold deq in Hit.
   rewrite Queue. cbn [CSRPortIFURequests.CSRPortIFURequests.address].
   by rewrite W Clean Hit. }
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 rewrite Eq in Tail.
 have [q [st [r [Left Old]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix _ _ _ (x::pre) post _ _ _ Cut Tail.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Left Old.
 have [q0 [older [k [w [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Old.
 subst x. destruct m;try discriminate Late;last exact (jumping_to _ _ Word Pop Bad).
 change (special (lane_store w)=true) in E.
 have Enter:=proj2 (andP E).
 have [old [remain [_ Both]]]:=CSRPortPCFetchWalk.CSRPortPCFetchWalk.read w _ Rep Enter.
 have Size:size (Store.acc 81781%num (lane_store w))= 39.
 { have First:=f_equal (@fst bits bits) Both. cbn [fst CSRPortPCFetchWalk.CSRPortPCFetchWalk.payload] in First.
   by rewrite First /CSRPortPCFetchWalk.CSRPortPCFetchWalk.key ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 exact (delayed w n _ Before Here Size Clean E Word Pop Bad).
Qed.
Print Assumptions actual.
End CSRPortIFUDeferredHistory.
