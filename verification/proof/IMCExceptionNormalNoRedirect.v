From NutProof Require IMCExceptionRouting.
From NutProof Require IMCExceptionCaptureWitness IMCExceptionExecutionFrame IMCExceptionJointTrapStep IMCExceptionNormalTransition IMCExceptionOrdinaryLink IMCExceptionPCExecutionNetRetireCaptureWitness IMCExceptionPCExecutionNetRetireQuietWitness IMCExceptionQuietWitness.
From NutProof Require FrontendIMCLegalInstructionDomain.
From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionPCExecutionNetNormalWitness IMCExceptionNormalFrontier IMCExceptionObservedHead.
Module IMCExceptionNormalNoRedirect.
Theorem actual_step choices inputs initial before after records(old:IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 is_zero(Store.acc 2%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->

 IMCExceptionRouting.IMCExceptionRouting.routing choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 (is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation (ActualFlatEdgeView.ActualFlatEdgeView.view_state (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) ->
 inhabited (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) after).
Proof.
 move=> Init LocalStep Run Link Eval Core AfterCore Top NoRedirect Boundary NextBank.
 pose base:=IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.project _ _ _ _ old.
 have Good:(forall c rest owner,IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.cells _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ base)=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCExceptionJointTrapStep.IMCExceptionJointTrapStep.expected _ _ _ _ _ (IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.joint _ _ _ _ base))).
 { move=> c rest owner Shape Owner Seen.
   exact(IMCExceptionObservedHead.IMCExceptionObservedHead.actual_head _ _ _ _ old c rest owner Core Boundary Shape Owner Seen). }
 have [next Transition]:=IMCExceptionPCExecutionNetNormalWitness.IMCExceptionPCExecutionNetNormalWitness.actual_step
   choices inputs initial before after records base Init LocalStep Run Link Eval Core AfterCore Top NoRedirect Good
     (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.bank _ _ _ _ old).
 have Prior:=IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.frontier _ _ _ _ old Core.
 have NextFront:=IMCExceptionNormalFrontier.IMCExceptionNormalFrontier.actual choices inputs initial before after records
   base next Init LocalStep Run Link Eval Core AfterCore NoRedirect Transition Prior.
 constructor. exact(IMCExceptionExecutionFrame.IMCExceptionExecutionFrame.install _ _ _ _ next (fun _=>NextFront) NextBank).
Qed.
End IMCExceptionNormalNoRedirect.
