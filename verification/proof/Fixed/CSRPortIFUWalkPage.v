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
From NutFixed Require Import CSRPortEventTrace LSUIdleHistory CSRPortIFUWalkBusy
 RFPortJointClearHistory RFPortJointTokenPriorFault.
Module CSRPortIFUWalkPage.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem clean choices inputs start :
 ProtocolRun.initial_run choices inputs start ->lo_assumptions_along choices inputs ->
 RFJointClearHistory.page_ok choices inputs start ->
 forall xs prev i final past rest (v:edge_view choices (F.Cycle (size xs)) prev i final),
 samples inputs=cat xs (i::rest) ->
 RFObservation.logged choices start xs prev past ->
 clear (lane_store v)=false ->
 is_zero (Store.acc 8409%num (lane_store v))=false ->
 Store.acc 8367%num (lane_store v)=from_nat 3 2 ->
 Store.acc 80464%num (lane_store v)=[::false].
Proof.
 move=> Init Along Page xs prev i final past rest v Split Log Clear Live Unit.
 destruct past as [|t past].
 - have [_ Eq]:=CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Log Logic.eq_refl.
   subst prev. exact (RFJointTokenPriorFault.initial choices _ _ _ _ _ v Init).
 have [prefix [before [j [u [Pre [_ [Eq Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 have Full:samples inputs=cat prefix (j::i::rest) by rewrite Split Eq -cats1 -catA.
 have Earlier:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Pre.
 have Trace:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Log.
 have [No|Busy]:=CSRPortIFUWalkBusy.CSRPortIFUWalkBusy.delayed choices inputs start Init Along
    prefix _ _ _ _ _ _ _ u v Full Earlier Eval Live Clear;first exact No.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along Split Trace.
 have [[_ LSU] _]:=RFJointClearHistory.seen choices inputs start Init Along Page xs _ _ _ _ _ v Split Trace Idle Busy.
 by rewrite LSU in Unit.
Qed.
Print Assumptions clean.
End CSRPortIFUWalkPage.
