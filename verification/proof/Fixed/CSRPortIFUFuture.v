(* The four integration proofs share one import of both translation histories. *)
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
From NutFixed Require Import RFPortJointClearHistory CSRPortIFUTrapWindow CSRPortIFUWalkPage
 CSRPortIFUStableHistory.
Module CSRPortIFUWalkDerive.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition owners choices inputs:=
 forall start,ProtocolRun.initial_run choices inputs start -> RFJointClearHistory.page_ok choices inputs start.
Theorem cleared choices inputs :
 lo_assumptions_along choices inputs -> owners choices inputs ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.
Proof.
 move=> Along Owned. apply (CSRPortIFUTrapWindow.CSRPortIFUTrapWindow.derived _ _ Along).
 move=> start xs final y x past rest Init Split Log Clear VM Live Keep Valid Unit Stop.
 have [q [mid [j [w [Tail [Y [Q _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [p [prev [i [v [Old [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have CY:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have CX:samples inputs=cat p (i::j::rest) by rewrite CY P -cats1 -catA.
 subst x.
 exact (CSRPortIFUWalkPage.CSRPortIFUWalkPage.clean choices inputs start Init Along (Owned _ Init)
    _ _ _ _ _ _ v CX Old Clear Valid Unit).
Qed.
End CSRPortIFUWalkDerive.

From NutFixed Require Import RFPortJointWalkFinal CSRPortIFUResult CSRPortPCObserved CSRPortIFUStableHistory.
Module CSRPortIFUActual.
Import CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem traps choices inputs :
 lo_assumptions_along choices inputs ->
 CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.
Proof.
 move=> Along. exact (CSRPortIFUWalkDerive.cleared choices inputs Along
   (fun start Init=>RFJointWalkFinal.page choices inputs start Init Along)).
Qed.
End CSRPortIFUActual.

From NutFixed Require Import RFPortJointWalkFinal CSRPortIFUResult CSRPortPCObservedFuture CSRPortIFUStableHistory.
From NutFixed Require Import CSRPortModeTime CSRPortPCResolvedViews CSRPortPCFuture
 CSRPortPCReplay CSRPortPCIntakeReplay CSRPortPCIBFTrace.
Module CSRPortIFUFuture.
Import CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem source choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 CSRPortIFUResult.CSRPortIFUResult.boundaries choices inputs ->
 CSRPortPCObservedFuture.CSRPortPCObservedFuture.execute choices inputs ->
 CSRPortPCFuture.CSRPortPCFuture.source choices inputs.
Proof.
 move=> Run Along Spans Execute.
 have Traps:=CSRPortIFUActual.traps choices inputs Along.
 have Requests:=CSRPortIFUResult.CSRPortIFUResult.requests choices inputs result Run Traps Spans.
 have Stream:=CSRPortPCIBFTrace.CSRPortPCIBFTrace.stream choices inputs result Run Requests.
 have Entries:=CSRPortPCIntakeReplay.CSRPortPCIntakeReplay.derive choices inputs result Run Stream.
 have Issue:=CSRPortPCReplay.CSRPortPCReplay.issued choices inputs result Run Entries.
 exact (CSRPortPCObservedFuture.CSRPortPCObservedFuture.derive choices inputs Issue Execute).
Qed.
Theorem checked choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 CSRPortIFUResult.CSRPortIFUResult.boundaries choices inputs ->
 CSRPortPCObservedFuture.CSRPortPCObservedFuture.execute choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
 CSRPortModeTime.CSRPortModeTime.windows choices inputs (CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices).
Proof.
 move=> Run Along Spans Execute.
 have Rule:=source choices inputs result Run Along Spans Execute.
 exact (conj (CSRPortPCFuture.CSRPortPCFuture.assertion77 _ _ _ Run Rule)
  (CSRPortPCFuture.CSRPortPCFuture.traps _ _ _ Run Rule)).
Qed.
End CSRPortIFUFuture.

(* Audit all four unchanged integration proofs in one shared traversal. *)
Definition ifu_future_assumption_audit := (@CSRPortIFUWalkDerive.cleared, (@CSRPortIFUActual.traps, (@CSRPortIFUFuture.source, @CSRPortIFUFuture.checked))).
Print Assumptions ifu_future_assumption_audit.
