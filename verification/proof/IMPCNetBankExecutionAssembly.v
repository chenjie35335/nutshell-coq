From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require PC45ObservedFormatBoundary IMObservedDIVCommitBoundary IMActualAllLoadsRFProgress GPRPhaseOriginalResetAssertions IMPCHeadBankNextStep IMStartupResetExecutionDomain.
From NutProof Require IMPCHeadBankExecutionAssembly IMPCNetHeadView.
Module IMPCNetBankExecutionAssembly.
Module Old:=IMPCHeadBankExecutionAssembly.IMPCHeadBankExecutionAssembly.
Module Net:=IMPCNetHeadView.IMPCNetHeadView.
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

(* This infrastructure is an internal obligation, never an added supported_run condition. *)
Definition actual_joint_observation_infrastructure choices inputs initial:Prop:=
 initialize choices inputs initial ->lo_assumptions_along choices inputs ->
 D.domain choices initial(Prefix.samples inputs) ->
 Startup.domain choices initial(Prefix.samples inputs) ->
 Boundary.observed_boundary choices inputs initial ->Format.observed_format choices inputs initial ->
 forall current records,S.execution choices initial(Prefix.samples inputs)current records ->
 exists joint:Head.view choices initial(Prefix.samples inputs)current,
 forall c rest owner,Head.cells _ _ _ _ joint=c::rest ->J.cell_owner c=Some owner ->
 J.wb_observed choices initial(Prefix.samples inputs)current owner ->J.cell_pc c=low 39(Head.expected _ _ _ _ joint).

Theorem infrastructure_to_head choices inputs initial:
 actual_joint_observation_infrastructure choices inputs initial ->Old.actual_joint_observation_infrastructure choices inputs initial.
Proof.
 move=>Infrastructure Init Along Domain Reset Div Formats current records Run.
 have[joint Good]:=Infrastructure Init Along Domain Reset Div Formats current records Run.
 exists(Net.view_of _ _ _ _ joint).
 exact(Net.compatible_from_observed_head _ _ _ _ joint Good).
Qed.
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
 move=>Infrastructure Init Along Domain Reset Div Formats current records History.
 exact(Old.execution_bank choices inputs initial(infrastructure_to_head _ _ _ Infrastructure)Init Along Domain Reset Div Formats current records History).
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
 move=>Infrastructure Init Along Domain Reset Div Formats History.
 exact(Old.original_at_point choices inputs initial current records(infrastructure_to_head _ _ _ Infrastructure)Init Along Domain Reset Div Formats History).
Qed.
End IMPCNetBankExecutionAssembly.
