From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require PC45ObservedFormatBoundary IMObservedDIVCommitBoundary IMActualAllLoadsRFProgress GPRPhaseOriginalResetAssertions IMPCHeadBankNextStep IMStartupResetExecutionDomain.
Module IMPCHeadBankExecutionAssembly.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module PC:=IMWeakPCFrontier.IMWeakPCFrontier.
Module Component:=IMWeakJointRFComponent.IMWeakJointRFComponent.
Module Format:=PC45ObservedFormatBoundary.PC45ObservedFormatBoundary.
Module Boundary:=IMObservedDIVCommitBoundary.IMObservedDIVCommitBoundary.
Module Progress:=IMActualAllLoadsRFProgress.IMActualAllLoadsRFProgress.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module B:=GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition initialize choices inputs initial:=
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial.
Definition clear {choices}(point:P.point choices):=
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices point)))=true.

Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module Head:=IMPCJointHeadInterface.IMPCJointHeadInterface.
Module Step:=IMPCHeadBankNextStep.IMPCHeadBankNextStep.
Module Startup:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.

(* Outstanding internal proof infrastructure. This is not a program boundary:
   the actual frontend induction must construct both witnesses from the stated
   execution and authorized domains. It is deliberately outside supported_run. *)
Definition actual_joint_observation_infrastructure choices inputs initial:Prop:=
 initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 D.domain choices initial(Prefix.samples inputs) ->
 Startup.domain choices initial(Prefix.samples inputs) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 forall current records,S.execution choices initial(Prefix.samples inputs)current records ->
 exists joint:Head.view choices initial(Prefix.samples inputs)current,
 forall c,List.In c(Head.cells _ _ _ _ joint) ->
 J.observed_raw_compatibility choices initial(Prefix.samples inputs)current c.

Theorem execution_bank choices inputs initial:
 actual_joint_observation_infrastructure choices inputs initial ->
 initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 D.domain choices initial(Prefix.samples inputs) ->
 Startup.domain choices initial(Prefix.samples inputs) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 forall current records,S.execution choices initial(Prefix.samples inputs)current records ->
 exists events,
 ledger_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events /\
 (clear current ->RF.state_relation(V.view_state(P.actual choices current))).
Proof.
 move=>Infrastructure Init Along Domain ResetDomain Div Formats current records History.
 induction History as[reset_inputs inputs0 states view First Eval PrefixRun Trace|before after records Past IH Link Eval].
 - exists[::]. split.
   + exact(ledger_first choices reset_inputs initial 0 inputs0 states view First Eval).
   + exact(proj1(Component.initialize choices reset_inputs initial 0 inputs0 states view First Eval)).
 - destruct IH as[events[Ledger Bank]].
   have[joint Compatible]:=Infrastructure Init Along Domain ResetDomain Div Formats before records Past.
   have[next_events[NextLedger[NextBank Originals]]]:=
    Step.actual_next_ledger_and_original_bank choices inputs initial before after records events joint
     Init Along Domain Past Link Eval Ledger Bank Compatible Div Formats.
   exists next_events. exact(conj NextLedger NextBank).
Qed.

Theorem original_at_point choices inputs initial current records:
 actual_joint_observation_infrastructure choices inputs initial ->
 initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 D.domain choices initial(Prefix.samples inputs) ->
 Startup.domain choices initial(Prefix.samples inputs) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 S.execution choices initial(Prefix.samples inputs)current records ->
 List.Forall(fun row=>B.original_assert(B.number row)choices(F.Cycle(P.cycle choices current))(P.states choices current))B.rows.
Proof.
 move=>Infrastructure Init Along Domain ResetDomain Div Formats History.
 have[events[Ledger Bank]]:=execution_bank choices inputs initial Infrastructure Init Along Domain ResetDomain Div Formats current records History.
 exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase(P.actual choices current)Bank).
Qed.
End IMPCHeadBankExecutionAssembly.
