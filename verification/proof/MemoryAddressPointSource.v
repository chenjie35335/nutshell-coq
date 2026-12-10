From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MemoryZeroStoreInstruction.
From NutProof Require MemoryDataPointOldHead EXMemoryCapturedAddress EXMemoryTraceQueueLegal MemoryCapturedDoubleReferenceWidth EXMemoryStoreQueueKinds EXMemoryHeadReferenceWidth.
Module MemoryAddressPointSource.
Theorem same_link_old_address_source q choices inputs initial (old current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured tail owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)old current ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=Some captured::tail ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->
 Store.acc 8337%num issue=from_nat 3 1 /\ DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured=
 LoCircuit.LoCircuit.fit(Fuint 39)(LoFirrtl.addB_ext(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue))(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8323%num issue))).
Proof.
 move=> Initialize Along Link Head Token At.
 destruct Link as[k previous0 i0 s0 i1 s1 tokens stores entry labels cache query output before after Execution Prefix TraceNext].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in Head, At.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have Queue:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_queue_history _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Member:List.In(Some captured)labels by rewrite Head;left.
 have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member q choices k s0 tokens stores entry labels captured Queue Member.
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound choices stores captured owner Witness Token.
 have OldAt:stores owner=Some issue.
 { rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k _ stores owner(ltn_trans Bound Age))in At. exact At. }
 have Labels:=EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_labels_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have All:=proj1(List.Forall_forall(EXMemoryReportJointExecution.EXMemoryReportJointExecution.captures_reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))labels)Labels.
 have Reached:=All(Some captured)Member captured erefl.
 exact(EXMemoryCapturedAddress.EXMemoryCapturedAddress.witnessed_address choices inputs initial stores captured owner issue Initialize Along Witness Reached Token OldAt).
Qed.
Print Assumptions same_link_old_address_source.
End MemoryAddressPointSource.
