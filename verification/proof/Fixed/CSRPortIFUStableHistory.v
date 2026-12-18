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
Module CSRPortIFUStableHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition live x:=lsb (Store.acc 5709%num x).
Definition vm:=CSRPortIFUFlow.CSRPortIFUFlow.vm.
Definition trap_redirect choices inputs:=
 forall start xs final y x past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::x::past) ->
 clear x=false ->vm x=true ->live y=true ->
 is_zero (Store.acc 77895%num x)=false ->clear y=true.
Theorem mode choices inputs start past:
 trap_redirect choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest y,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (y::past) ->
 clear y=false ->live y=true ->vm y=true.
Proof.
 move=> Watch Init. induction past as [|x past IH];move=> xs final rest y Split Log Clean Live.
 - have [p [prev [i [v [Tail [Value _]]]]]]:=peel _ _ _ _ _ _ Log.
   subst y. have Old:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Tail Logic.eq_refl).
   subst prev.
   have [st [Root Zero]]:=CSRPortIFUValidCell.CSRPortIFUValidCell.initial _ _ _
    CSRPortIFUValidCell.CSRPortIFUValidCell.Live Init.
   have Carry:=CSRPortIFUValidCell.CSRPortIFUValidCell.carry v CSRPortIFUValidCell.CSRPortIFUValidCell.Live _ Root.
   cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in Zero,Carry.
   by rewrite /live Carry Zero in Live.
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 subst x y.
 have Carry:=CSRPortIFUValidCell.CSRPortIFUValidCell.carry w CSRPortIFUValidCell.CSRPortIFUValidCell.Live _ (view_root v).
 cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in Carry.
 have Fresh:=Live. rewrite /live Carry in Fresh.
 have [Warm [NoFlush Source]]:=CSRPortIFURenew.CSRPortIFURenew.origin v Fresh.
 rewrite (proj1 (CSRPortIFUClean.CSRPortIFUClean.pulses v)) in NoFlush.
 have Clear:clear (lane_store v)=false by move:NoFlush;case:(clear _).
 have Prev:vm (lane_store v)=true.
 { destruct Source as [[_ Mode]|[Busy _]];first exact Mode.
   exact (IH _ _ _ _ CY Tail Clear Busy). }
 case Trap:(is_zero (Store.acc 77895%num (lane_store v))).
 - unfold vm,CSRPortIFUFlow.CSRPortIFUFlow.vm.
   by rewrite (CSRPortIFUStable.CSRPortIFUStable.invariant v w Warm Clean Trap).
 have Reset:=Watch _ _ _ _ _ _ _ Init Split Log Clear Prev Live Trap.
 by rewrite Clean in Reset.
Qed.
Print Assumptions mode.
End CSRPortIFUStableHistory.
