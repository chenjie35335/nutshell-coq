From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView DUTFrontendPipelineHistory EXMemoryReportExecutionAncestor IMCNoExceptionExecutionDomain IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExecutionNetNormalWitness IMCPCExecutionNormalFrontierStep IMCPCExecutionNormalTransition IMCPCJointInvariantDraft IMCPCJointSchema IMCPCNormalSuccessorFrontier IMCPCObservedNormalNetHead IMCPCObservedNormalNetSuccessorBoundary LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge RFPhaseCorrespondence.

Module IMCPCExecutionNormalNetCoupledStep.

Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Theorem actual_step choices inputs initial before after records(old:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 is_zero(Store.acc 2%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_first_successor_raw choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before old ->
 (is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 exists next:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after,IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after old next /\IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Boundary Carries Bank.
 have Good:forall c rest owner,IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old)=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old)).
 { move=>c rest owner Shape Owner Observed.
   exact(IMCPCObservedNormalNetHead.IMCPCObservedNormalNetHead.actual_head choices inputs initial before old c rest owner Init Domain Boundary Carries Shape Owner Observed). }
 have[next Transition]:=IMCPCExecutionNetNormalWitness.IMCPCExecutionNetNormalWitness.actual_step choices inputs initial before after records old Init Domain Run Link Eval Core AfterCore Top NoRedirect Good Bank.
 exists next. split;first exact Transition.
 exact(IMCPCExecutionNormalFrontierStep.IMCPCExecutionNormalFrontierStep.actual choices inputs initial before after records old next Init Domain Run Link Core AfterCore NoRedirect Transition Carries).
Qed.
End IMCPCExecutionNormalNetCoupledStep.
