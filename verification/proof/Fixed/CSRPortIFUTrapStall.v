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
From NutFixed Require Import CSRPortData CSRPortIdleWiring CSRPortTrapPulse CSRPortIFUClear CSRPortIFUTrapCommit
 CSRPortIFUStableHistory CSRPortIFUFaultStall CSRPortIFUFaultLSU CSRPortIFURedirectCause.
Module CSRPortIFUTrapStall.
Import CSRPortIFUStableHistory.CSRPortIFUStableHistory CSRPortData.CSRPortData.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition delayed x:=
 is_zero (Store.acc 76041%num x)=true /\ is_zero (Store.acc 8409%num x)=false /\
 ((Store.acc 8367%num x=from_nat 3 2 /\ is_zero (Store.acc 76438%num x)=true) \/
  (Store.acc 8367%num x=from_nat 3 1 /\ is_zero (Store.acc 76439%num x)=true /\
   Store.acc 76059%num x=[::false] /\ Store.acc 76024%num x=[::false] /\ Store.acc 76021%num x=[::false])).
Theorem stalled {choices p0 p1 previous i0 s0 i1 s1}
 (v:edge_view choices p0 previous i0 s0) (w:edge_view choices p1 s0 i1 s1):
 let x:=lane_store v in
 clear x=false -> live (lane_store w)=true -> is_zero (Store.acc 77895%num x)=false ->
 clear (lane_store w)=false -> delayed x.
Proof.
 move=> x Clear Live Trap Keep.
 have Carry:=CSRPortIFUValidCell.CSRPortIFUValidCell.carry w CSRPortIFUValidCell.CSRPortIFUValidCell.Live _ (view_root v).
 cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in Carry.
 have Fresh:=Live. rewrite /live Carry in Fresh.
 have [Warm [NoFlush Source]]:=CSRPortIFURenew.CSRPortIFURenew.origin v Fresh.
 have snap:=ActualEdgeSnapshot.snap v.
 have Hit:active x 77895%num=true by rewrite /active Trap.
 have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.pulse snap.
 cbn zeta in Pulse. rewrite (CSRPortIdleWiring.CSRPortIdleWiring.n75994 snap) in Pulse.
 have LiveX:is_zero (Store.acc 8409%num x)=false.
 { rewrite (CSRPortIdleWiring.CSRPortIdleWiring.n75993 snap) in Pulse.
   unfold x,lane_store in Hit |- *. rewrite Pulse in Hit.
   exact (negbTE (proj1 (andP (proj2 (andP Hit))))). }
 split.
 - case Csr:(is_zero (Store.acc 76041%num x));first reflexivity.
   have Cause:CSRPortIFURedirectCause.CSRPortIFURedirectCause.cause x=true
     by rewrite /CSRPortIFURedirectCause.CSRPortIFURedirectCause.cause Trap;case:(is_zero (Store.acc 78459%num _)).
   by rewrite (CSRPortIFUClear.CSRPortIFUClear.commit v w Warm Csr Cause) in Keep.
 split;first exact LiveX.
 case Done:(is_zero (Store.acc 8856%num x));last
   by rewrite (CSRPortIFUTrapCommit.CSRPortIFUTrapCommit.commit v w Warm Clear Done Trap) in Keep.
 have [M|[Unit Stop]]:=CSRPortIFUFaultStall.CSRPortIFUFaultStall.stall v LiveX Done.
 - left;exact M.
 right;exact (conj Unit (conj Stop (CSRPortIFUFaultLSU.CSRPortIFUFaultLSU.stalled v Stop))).
Qed.
Print Assumptions stalled.
End CSRPortIFUTrapStall.
