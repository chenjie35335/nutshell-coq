From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMNoExceptionMemoryReachedPoint IMNoExceptionRunBoundary IMNoExceptionExecutionDomain IMNoExceptionTrapClear ActualResetInputWidth MscratchPhaseControl MemoryProofSupportLayers MemoryCompletionSupportLayer MemoryCompletionObservedSupport DUTMemoryReportWidthOwnerExecution LoRunPrefixSamples ActualFlatEdgeView ActualRegisterLane.
Module IMNoExceptionMemoryTrapSupports.















Local Opaque lo_module_0_stmts lo_module_0_ports firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem reached_trap_clear choices inputs initial id source:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 is_zero(Store.acc 1297%num source)=true ->is_zero(Store.acc 42680%num source)=true.
Proof.
 move=>Init Domain Reached Reset.
 have[current[records[Execution[Cycle Source]]]]:=NutProof.IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id source Init Reached.
 rewrite Source in Reset|-*.
 apply(NutProof.IMNoExceptionTrapClear.IMNoExceptionTrapClear.actual_trap_clear choices _ initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)Init Domain current records Execution).
 by rewrite(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Qed.
Lemma reached_reset_alias choices inputs initial id source:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 Store.acc 1297%num source=Store.acc 2%num source.
Proof.
 move=>Init Reached.
 have[current[records[Execution[Cycle Source]]]]:=NutProof.IMNoExceptionMemoryReachedPoint.IMNoExceptionMemoryReachedPoint.recover choices inputs initial id source Init Reached.
 have ViewReached:NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
 { by rewrite -Source. }
 rewrite Source. exact(ActualResetInputWidth.ActualResetInputWidth.reached_reset_alias(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id ViewReached).
Qed.
Theorem memory_no_trap choices inputs initial:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial.
Proof.
 move=>Init Domain id source Reached Window Reset.
 apply(reached_trap_clear choices inputs initial id source Init Domain Reached).
 by rewrite(reached_reset_alias choices inputs initial id source Init Reached).
Qed.
Theorem completion_no_trap choices inputs initial:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->NutProof.MemoryCompletionSupportLayer.MemoryCompletionSupportLayer.completion_no_trap_run choices inputs initial.
Proof.
 move=>Init Domain id source Reached[_[_ Reset]].
 exact(reached_trap_clear choices inputs initial id source Init Domain Reached Reset).
Qed.
Theorem observed_completion_no_trap choices inputs initial:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->NutProof.MemoryCompletionObservedSupport.MemoryCompletionObservedSupport.observed_completion_no_trap_run choices inputs initial.
Proof.
 move=>Init Domain. apply(NutProof.MemoryCompletionObservedSupport.MemoryCompletionObservedSupport.old_completion_implies_observed choices inputs initial).
 exact(completion_no_trap choices inputs initial Init Domain).
Qed.
(* Two of the old endpoint's four semantic supports now follow internally
   from the single shared operating boundary, not additional assumptions. *)
Theorem boundary_no_traps choices inputs:
 NutProof.IMNoExceptionRunBoundary.IMNoExceptionRunBoundary.supported_run choices inputs ->forall initial,
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial /\NutProof.MemoryCompletionObservedSupport.MemoryCompletionObservedSupport.observed_completion_no_trap_run choices inputs initial.
Proof.
 move=>Support initial Init. have Domain:=NutProof.IMNoExceptionRunBoundary.IMNoExceptionRunBoundary.actual_domain choices inputs initial Support Init.
 exact(conj(memory_no_trap choices inputs initial Init Domain)(observed_completion_no_trap choices inputs initial Init Domain)).
Qed.
End IMNoExceptionMemoryTrapSupports.
Print Assumptions IMNoExceptionMemoryTrapSupports.boundary_no_traps.
