From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryNormalPendingOwnerStep.
Module EXMemoryNormalPendingOwner.
Theorem pending_same_ex_owner q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.owned(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry.
Proof.
 move=> Initialize Along Domain Execution.
 induction Execution as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Execution IH Prefix NextHistory].
 - move=> Busy. have Inner:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)edge_inputs states view First.
   rewrite Inner in Busy. discriminate Busy.
 - have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output Initialize Along Execution.
   exact(EXMemoryNormalPendingOwnerStep.EXMemoryNormalPendingOwnerStep.advance_owned q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output i1 s1 v1 Initialize Along Domain Execution Flow IH).
Qed.
Print Assumptions pending_same_ex_owner.
End EXMemoryNormalPendingOwner.
