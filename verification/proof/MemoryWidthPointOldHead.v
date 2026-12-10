From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestor MemoryWidthLabelledOldHead.
Module MemoryWidthPointOldHead.
Definition point_store {choices}(p:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Store.t:=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices p).
Theorem same_link_old_head_width q choices inputs initial (old current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured tail:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)old current ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=Some captured::tail ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current) ->
 is_zero(Store.acc(EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_valid q)(point_store current))=false ->
 Store.acc(MemoryQueueCheckerHead.MemoryQueueCheckerHead.checker_wire(MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q))(point_store current)=Store.acc(EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_width q)(point_store current).
Proof.
 move=> Initialize Along Link Head SameOwner Evaluate Valid.
 destruct Link as[k previous0 i0 s0 i1 s1 tokens stores entry labels cache query output before after Execution Prefix TraceNext].
 cbn [EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual point_store] in Head, SameOwner, Evaluate, Valid |- *.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous0 i0 s0 before tokens stores entry labels cache query output Execution.
 exact(MemoryWidthLabelledOldHead.MemoryWidthLabelledOldHead.same_owner_old_head_width q choices inputs initial k previous0 i0 s0 i1 s1 tokens stores entry labels cache query output captured tail before after Initialize Along History Evaluate Head SameOwner Valid).
Qed.
Print Assumptions same_link_old_head_width.
End MemoryWidthPointOldHead.
