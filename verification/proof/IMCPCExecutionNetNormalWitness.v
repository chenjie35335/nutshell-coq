From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView DUTFrontendPipelineHistory EXMemoryReportExecutionAncestor FetchRedirectCancellation FetchResetAliases IMCCaptureControlFacts IMCNoExceptionExecutionDomain IMCPCConcreteCausalLedger IMCPCExecutionCaptureWitness IMCPCExecutionCoupledState IMCPCExecutionNetRetireCaptureWitness IMCPCExecutionNetRetireQuietWitness IMCPCExecutionNormalTransition IMCPCExecutionQuietWitness IMCPCExpectedCursorLedger IMCPCJointInvariantDraft IMCPCJointSchema LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge RFPhaseCorrespondence.

Module IMCPCExecutionNetNormalWitness.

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
 (forall c rest owner,IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ (IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old)=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ (IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old))) ->
 (is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 exists next:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after,IMCPCExecutionNormalTransition.IMCPCExecutionNormalTransition.step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after old next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Good Bank.
 have Reset:is_zero(Store.acc 1343%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
 { rewrite(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). exact Core. }
 have Flush:is_zero(Store.acc 47254%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
 { have[_[FrontFlush _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   by rewrite FrontFlush NoRedirect. }
 case NoCapture:(is_zero(Store.acc 47215%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 - case Retire:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before)=>[owner|].
   + exact(IMCPCExecutionNetRetireQuietWitness.IMCPCExecutionNetRetireQuietWitness.actual_step choices inputs initial before after records old owner Init Domain Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire Good Bank).
   + exact(IMCPCExecutionQuietWitness.IMCPCExecutionQuietWitness.actual_step choices (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after records old Init (IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.imc_domain _ _ _ Domain) Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire).
 - have Capture:IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)by split;[exact Reset|split;[exact Flush|exact NoCapture]].
   case Retire:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before)=>[owner|].
   + exact(IMCPCExecutionNetRetireCaptureWitness.IMCPCExecutionNetRetireCaptureWitness.actual_step choices inputs initial before after records old owner Init Domain Run Link Eval Core AfterCore Top NoRedirect Capture Retire Good Bank).
   + exact(IMCPCExecutionCaptureWitness.IMCPCExecutionCaptureWitness.actual_step choices (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after records old Init (IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.imc_domain _ _ _ Domain) Run Link Eval Core AfterCore Top NoRedirect Capture Retire).
Qed.
End IMCPCExecutionNetNormalWitness.
