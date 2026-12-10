From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCacheRetainedOwnerStepExplicit.
Module EXMemoryCacheRetainedOwnerExplicit.
Theorem cache_cpu_has_retained_owner q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.retained q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k stores entry cache.
Proof.
 move=> Initialize Along Execution.
 induction Execution as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Execution IH Prefix NextHistory].
 - move=> c At Chosen. discriminate At.
 - have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Execution.
   exact(EXMemoryCacheRetainedOwnerStepExplicit.EXMemoryCacheRetainedOwnerStepExplicit.advance_retained q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Execution Flow IH).
Qed.
Print Assumptions cache_cpu_has_retained_owner.
End EXMemoryCacheRetainedOwnerExplicit.
