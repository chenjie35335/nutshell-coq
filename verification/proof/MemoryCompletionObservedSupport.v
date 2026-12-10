From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryCompletionSupportLayer MemoryProofSupportLayers EXMemoryReportExecutionAncestorFacts MemoryQueueReferenceDequeue.
Module MemoryCompletionObservedSupport.
Definition point_store {choices}(p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Store.t:=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
(* A semantic proof cut, not a circuit guarantee: only a real selected LSU
   completion that later reaches its own active reference-memory observation
   is restricted. Other completed faults, cancelled owners and reset
   observations impose no trap condition through this predicate. *)
Definition observed_window q choices inputs initial (before current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)owner(issue:Store.t):Prop:=
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)2 before current /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)=Some owner /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before owner=Some issue /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.ordinary_memory_word(Store.acc 8378%num issue) /\
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completing_lsu(point_store before) /\
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(point_store current)=true /\
 is_zero(Store.acc 1297%num(point_store current))=true.
Definition observed_completion_no_trap_run choices inputs initial:Prop:=
 forall q before current owner issue,observed_window q choices inputs initial before current owner issue ->
 is_zero(Store.acc 42680%num(point_store before))=true.
Lemma ancestor_two_left_actual q choices initial whole before current:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole 2 before current ->EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial whole before.
Proof.
 move=> Chain. inversion Chain;subst.
 eapply EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution; eassumption.
Qed.
Theorem old_completion_implies_observed choices inputs initial:
 MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial ->
 observed_completion_no_trap_run choices inputs initial.
Proof.
 move=> Strong q before current owner issue Window.
 destruct Window as[Chain[EX[Checker[At[Ordinary[Completing[Reference Normal]]]]]]].
 have E:=ancestor_two_left_actual _ _ _ _ _ _ Chain.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices before)E.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices before)History
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)).
 exact(Strong(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(point_store before)Reached Completing).
Qed.
Theorem observed_completion_current choices inputs initial q before current owner issue:
 observed_completion_no_trap_run choices inputs initial ->
 observed_window q choices inputs initial before current owner issue ->
 is_zero(Store.acc 42680%num(point_store before))=true.
Proof. move=> Domain. exact(Domain q before current owner issue). Qed.
Print Assumptions old_completion_implies_observed.
Print Assumptions observed_completion_current.
End MemoryCompletionObservedSupport.
