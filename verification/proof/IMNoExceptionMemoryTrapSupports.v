From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionMemoryReachedPoint IMNoExceptionRunBoundary IMNoExceptionExecutionDomain IMNoExceptionTrapClear ActualResetInputWidth MscratchPhaseControl MemoryProofSupportLayers MemoryCompletionSupportLayer MemoryCompletionObservedSupport DUTMemoryReportWidthOwnerExecution LoRunPrefixSamples ActualFlatEdgeView ActualRegisterLane.
Module IMNoExceptionMemoryTrapSupports.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module MR:=DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.
Module Recover:=IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Boundary:=IMNoExceptionRunBoundary.IMNoExceptionRunBoundary.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module Trap:=IMNoExceptionTrapClear.IMNoExceptionTrapClear.
Module Pending:=MemoryProofSupportLayers.MemoryProofSupportLayers.
Module Complete:=MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.
Module Observed:=MemoryCompletionObservedSupport.MemoryCompletionObservedSupport.
Local Opaque lo_module_0_stmts lo_module_0_ports R.eval_module.
Theorem reached_trap_clear choices inputs initial id source:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->
 MR.reached choices initial(Prefix.samples inputs)id source ->
 is_zero(Store.acc 1297%num source)=true ->is_zero(Store.acc 42680%num source)=true.
Proof.
 move=>Init Domain Reached Reset.
 have[current[records[Execution[Cycle Source]]]]:=Recover.recover choices inputs initial id source Init Reached.
 rewrite Source in Reset|-*.
 apply(Trap.actual_trap_clear choices _ initial(Prefix.samples inputs)Init Domain current records Execution).
 by rewrite(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal(P.actual choices current)).
Qed.
Lemma reached_reset_alias choices inputs initial id source:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 MR.reached choices initial(Prefix.samples inputs)id source ->
 Store.acc 1297%num source=Store.acc 2%num source.
Proof.
 move=>Init Reached.
 have[current[records[Execution[Cycle Source]]]]:=Recover.recover choices inputs initial id source Init Reached.
 have ViewReached:MR.reached choices initial(Prefix.samples inputs)id(A.lane_store(P.actual choices current)).
 { by rewrite -Source. }
 rewrite Source. exact(ActualResetInputWidth.ActualResetInputWidth.reached_reset_alias(P.actual choices current)initial(Prefix.samples inputs)id ViewReached).
Qed.
Theorem memory_no_trap choices inputs initial:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->Pending.memory_no_trap_run choices inputs initial.
Proof.
 move=>Init Domain id source Reached Window Reset.
 apply(reached_trap_clear choices inputs initial id source Init Domain Reached).
 by rewrite(reached_reset_alias choices inputs initial id source Init Reached).
Qed.
Theorem completion_no_trap choices inputs initial:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->Complete.completion_no_trap_run choices inputs initial.
Proof.
 move=>Init Domain id source Reached[_[_ Reset]].
 exact(reached_trap_clear choices inputs initial id source Init Domain Reached Reset).
Qed.
Theorem observed_completion_no_trap choices inputs initial:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 D.domain choices initial(Prefix.samples inputs) ->Observed.observed_completion_no_trap_run choices inputs initial.
Proof.
 move=>Init Domain. apply(Observed.old_completion_implies_observed choices inputs initial).
 exact(completion_no_trap choices inputs initial Init Domain).
Qed.
(* Two of the old endpoint's four semantic supports now follow internally
   from the single shared operating boundary, not additional assumptions. *)
Theorem boundary_no_traps choices inputs:
 Boundary.supported_run choices inputs ->forall initial,
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 Pending.memory_no_trap_run choices inputs initial /\Observed.observed_completion_no_trap_run choices inputs initial.
Proof.
 move=>Support initial Init. have Domain:=Boundary.actual_domain choices inputs initial Support Init.
 exact(conj(memory_no_trap choices inputs initial Init Domain)(observed_completion_no_trap choices inputs initial Init Domain)).
Qed.
End IMNoExceptionMemoryTrapSupports.
Print Assumptions IMNoExceptionMemoryTrapSupports.boundary_no_traps.
