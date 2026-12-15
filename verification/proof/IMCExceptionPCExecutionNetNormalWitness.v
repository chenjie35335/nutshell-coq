From NutProof Require IMCExceptionCaptureWitness IMCExceptionExecutionFrame IMCExceptionJointTrapStep IMCExceptionNormalTransition IMCExceptionOrdinaryLink IMCExceptionPCExecutionNetRetireCaptureWitness IMCExceptionPCExecutionNetRetireQuietWitness IMCExceptionQuietWitness.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView DUTFrontendPipelineHistory EXMemoryReportExecutionAncestor FetchRedirectCancellation FetchResetAliases IMCCaptureControlFacts IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExpectedCursorLedger IMCPCJointInvariantDraft IMCPCJointSchema LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge RFPhaseCorrespondence.

Module IMCExceptionPCExecutionNetNormalWitness.

Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Theorem actual_step choices inputs initial before after records(old:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 is_zero(Store.acc 2%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 (forall c rest owner,IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old)=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ old))) ->
 (is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 exists next:IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after,IMCExceptionNormalTransition.IMCExceptionNormalTransition.step choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after old next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Good Bank.
 have Reset:is_zero(Store.acc 1343%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
 { rewrite(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). exact Core. }
 have Flush:is_zero(Store.acc 47254%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
 { have[_[FrontFlush _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before).
   by rewrite FrontFlush NoRedirect. }
 case NoCapture:(is_zero(Store.acc 47215%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 - case Retire:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before)=>[owner|].
   + exact(IMCExceptionPCExecutionNetRetireQuietWitness.IMCExceptionPCExecutionNetRetireQuietWitness.actual_step choices inputs initial before after records old owner Init Domain Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire Good Bank).
   + exact(IMCExceptionQuietWitness.IMCExceptionQuietWitness.actual_step choices (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after records old Init (proj1 Domain) Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire).
 - have Capture:IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)by split;[exact Reset|split;[exact Flush|exact NoCapture]].
   case Retire:(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before)=>[owner|].
   + exact(IMCExceptionPCExecutionNetRetireCaptureWitness.IMCExceptionPCExecutionNetRetireCaptureWitness.actual_step choices inputs initial before after records old owner Init Domain Run Link Eval Core AfterCore Top NoRedirect Capture Retire Good Bank).
   + exact(IMCExceptionCaptureWitness.IMCExceptionCaptureWitness.actual_step choices (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after records old Init (proj1 Domain) Run Link Eval Core AfterCore Top NoRedirect Capture Retire).
Qed.
End IMCExceptionPCExecutionNetNormalWitness.
