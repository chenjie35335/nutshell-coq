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
From NutFixed Require Import CSRPortIFUCrossState CSRPortIFUAlignment CSRPortIFUPop
 CSRPortPCFetchTrace CSRPortPCIBFGo CSRPortPCIBFPorts.
From NutFixed Require Import CSRPortIFUHalf CSRPortIFUJumpHold CSRPortIFUFire CSRPortIFUOrdered
 CSRPortIFUChain CSRPortIFURequests CSRPortIFUStableHistory CSRPortPCFetchWalk.
Module CSRPortIFUJumpHistory.
Import CSRPortIFUCrossState.CSRPortIFUCrossState CSRPortPCIBFPulse.CSRPortPCIBFPulse.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIBFBridge.CSRPortPCIBFBridge CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortIFUHalf.CSRPortIFUHalf.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Watch:CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.
Theorem ready_at start xs final x past rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) -> ready x past.
Proof.
 move=> Init Split Log Hit.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [p [prev [i [v [Tail [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log. subst x.
 have CX:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have [Prior [_ Eq]]:=CSRPortIFUOrdered.CSRPortIFUOrdered.link v past
   (CSRPortIFUOrdered.CSRPortIFUOrdered.history _ _ _ Run Watch _ _ Init _ _ _ CX Tail).
 have On:=CSRPortIFUChain.CSRPortIFUChain.front v _ Rep Eq Hit.
 exact (conj (CSRPortIFURequests.CSRPortIFURequests.front _ _ Prior On) On).
Qed.
Theorem retained start past:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) -> cold y=false ->CSRPortIFUJumpHold.CSRPortIFUJumpHold.valid y past.
Proof.
 move=> Init. induction past as [|x past IH];move=> xs final rest y Split Log Low.
 - have [p [prev [i [v [Tail [Value [Cut Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
   have Old:=proj1 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   have C0:samples inputs=cat p (i::rest) by rewrite Split Cut -cats1 -catA.
   have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run C0 Eval.
   by rewrite Value /cold Reset Old in Low.
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have CX:samples inputs=cat p (i::j::rest) by rewrite CY P -cats1 -catA.
 subst x y.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX Eval.
 have Bit:Store.acc 2%num (lane_store v)=[::cold (lane_store v)]
   by rewrite /cold Reset;case:(size p==0).
 case Cold:(cold (lane_store v)).
 - exact (CSRPortIFUJumpHold.CSRPortIFUJumpHold.reset _ _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_introl Cold))).
 case Clear:(clear (lane_store v)).
 - exact (CSRPortIFUJumpHold.CSRPortIFUJumpHold.reset _ _ (CSRPortPCIBFFlush.CSRPortPCIBFFlush.idle v w Bit (or_intror Clear))).
 have [m Mode]:=CSRPortPCIBFMode.CSRPortPCIBFMode.actual v _ _ _ _ Init Old.
 have Carry:=CSRPortPCIBFStep.CSRPortPCIBFStep.observed v w m Bit Cold Clear Mode.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ CY Tail.
 have [h [t [b [At _]]]]:=Rep.
 have Route:=CSRPortIFUPop.CSRPortIFUPop.pop v _ _ _ _ Mode Clear At.
 have Safe:CSRPortIFUHalf.CSRPortIFUHalf.safe (lane_store v) past :=
   conj Cold (conj Clear (ready_at _ _ _ _ _ _ Init CY Tail)).
 exact (CSRPortIFUJumpHold.CSRPortIFUJumpHold.advance _ _ _ _ Safe (IH _ _ _ _ CY Tail Cold) Mode Carry Route).
Qed.
Theorem necessary start xs final rest y past:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) ->
 Store.acc 86762%num y=code Jump ->cold y=false ->fire y=true ->
 ~CSRPortIFUFire.CSRPortIFUFire.fragments Jump y ->
 exists x post pre,
 past=post++x::pre /\ jumping x=true /\ CSRPortIFUAlignment.CSRPortIFUAlignment.deq x=true /\
 Store.acc 81781%num y=Store.acc 81779%num x /\
 Store.acc 86754%num y=CSRPortPCIBFPorts.CSRPortPCIBFPorts.put (Store.acc 81781%num y) /\
 CSRPortPCIBFPorts.CSRPortPCIBFPorts.put (Store.acc 81781%num y)<>Store.acc 81779%num y.
Proof.
 move=> Init Split Log Mode Warm Fire Bad.
 have State:=retained _ _ Init _ _ _ _ Split Log Warm Mode.
 have [p [prev [i [v [_ [Y _]]]]]]:=peel _ _ _ _ _ _ Log. subst y.
 have Live:=proj1 (CSRPortPCIBFGo.CSRPortPCIBFGo.enabled (ActualEdgeSnapshot.snap v) Fire).
 have [Head [tail Here]]:=ready_at _ _ _ _ _ _ Init Split Log Live.
 case:State=>[[x [post [pre [Cut [J [D [Old Save]]]]]]]|[a [b [t [Front H]]]]].
 - exists x,post,pre. rewrite Head in Save Old.
   refine (conj Cut (conj J (conj D (conj Old (conj Save _))))). rewrite -Save. exact Bad.
 rewrite Here /CSRPortIFURequests.CSRPortIFURequests.input in Front. inversion Front;subst b.
 exfalso. apply Bad.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [old [remain [_ Both]]]:=CSRPortPCFetchWalk.CSRPortPCFetchWalk.read v _ Rep Live.
 have Value:=f_equal (@snd bits bits) Both. cbn [snd CSRPortPCFetchWalk.CSRPortPCFetchWalk.payload] in Value.
 change (Store.acc 86754%num (lane_store v)=Store.acc 81779%num (lane_store v)).
 by rewrite H Value /CSRPortPCIBFPorts.CSRPortPCIBFPorts.put /CSRPortPCFetchWalk.CSRPortPCFetchWalk.key
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Run.
Print Assumptions necessary.
End CSRPortIFUJumpHistory.
