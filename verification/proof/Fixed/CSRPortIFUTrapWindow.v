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
From NutFixed Require Import CSRPortIFUStable CSRPortIFURenew CSRPortIFUClean CSRPortIFUValidCell CSRPortIFUFlow.
From NutFixed Require Import CSRPortIFUStableHistory CSRPortEventTrace CSRPortIFUTrapStall
 CSRPortIFUTrapData CSRPortIFUTrapLimit LSUIdleHistory.
Module CSRPortIFUTrapWindow.
Import CSRPortIFUStableHistory.CSRPortIFUStableHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition late_page choices inputs:=
 forall start xs final y x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 clear x=false ->vm x=true ->live y=true -> clear y=false ->
 is_zero (Store.acc 8409%num x)=false ->Store.acc 8367%num x=from_nat 3 2 ->
 is_zero (Store.acc 76438%num x)=true ->Store.acc 80464%num x=[::false].
Theorem derived choices inputs :
 lo_assumptions_along choices inputs ->
 late_page choices inputs ->trap_redirect choices inputs.
Proof.
 move=> Along Prior start xs final y x past rest Init Split Log Clear VM Live Trap.
 case Keep:(clear y);first reflexivity.
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have CX:samples inputs=cat p (i::j::rest) by rewrite CY P -cats1 -catA.
 subst x y.
 have [Off [Valid Slow]]:=CSRPortIFUTrapStall.CSRPortIFUTrapStall.stalled v w Clear Live Trap Keep.
 have snap:=ActualEdgeSnapshot.snap v.
 have No : is_zero (Store.acc 77895%num (lane_store v))=true.
 { destruct Slow as [[M Stop]|[L [_ [PF [LD ST]]]]].
   - have E:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Old.
     have [_ Idle]:=LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along CX E.
     have Page:=Prior _ _ _ _ _ _ _ Init Split Log Clear VM Live Keep Valid M Stop.
     have Safe:=CSRPortIFUTrapData.CSRPortIFUTrapData.mdu snap M Idle Page.
     unfold ProtocolRun.initial_run in Init.
     exact (CSRPortIFUTrapLimit.CSRPortIFUTrapLimit.inactive _ _ _ _ _ _ Init Old _ _ _ v (or_intror M) Off Safe).
   - have Safe:=CSRPortIFUTrapData.CSRPortIFUTrapData.lsu snap PF LD ST.
     unfold ProtocolRun.initial_run in Init.
     exact (CSRPortIFUTrapLimit.CSRPortIFUTrapLimit.inactive _ _ _ _ _ _ Init Old _ _ _ v (or_introl L) Off Safe). }
 by rewrite No in Trap.
Qed.
Print Assumptions derived.
End CSRPortIFUTrapWindow.
