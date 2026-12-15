From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTFrontendPipelineHistory EXMemoryReportExecutionAncestor FetchRedirectLiveWBOwner FetchResetAliases IBFIdleOddNoValid IMCNoExceptionExecutionDomain IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExecutionNormalFrontierRedirectStep IMCPCExecutionNormalNetCoupledStep IMCPCExecutionNormalNetRedirectWitness IMCPCJointInvariantDraft IMCPCJointSchema IMCPCNormalSuccessorFrontier IMCPCObservedNormalNetHead IMCPCObservedNormalNetSuccessorBoundary LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge ParameterizedRFTransitionCone RFPhaseCorrespondence.

Module IMCPCExecutionNormalNetStep.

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
 IMCPCObservedNormalNetSuccessorBoundary.IMCPCObservedNormalNetSuccessorBoundary.observed_first_successor_raw choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before old ->
 (is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))) ->
 exists next:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after,IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)after next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top Boundary Carries Bank.
 case NoRedirect:(is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 - have[next[_ NextCarries]]:=IMCPCExecutionNormalNetCoupledStep.IMCPCExecutionNormalNetCoupledStep.actual_step choices inputs initial before after records old Init Domain Run Link Eval Core AfterCore Top NoRedirect Boundary Carries Bank.
   exists next. exact NextCarries.
 - have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46584%num 1324%num 1 ltac:(apply FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.pending;cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.statements List.In];tauto)ltac:(apply FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.field_type;cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.fields List.In];tauto).
   have Width:size(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)) = 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have[bit Shape]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ Width.
   have Redirect:Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::true].
   { destruct bit;first exact Shape. by rewrite Shape in NoRedirect. }
   have FetchClear:is_zero(Store.acc 46594%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
   { by rewrite(FetchResetAliases.FetchResetAliases.pc_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)). }
   have Good:forall c rest owner,IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old)=c::rest ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c=Some owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before owner ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old)).
   { move=>c rest owner Cells Owner Observed.
     exact(IMCPCObservedNormalNetHead.IMCPCObservedNormalNetHead.actual_head choices inputs initial before old c rest owner Init Domain Boundary Carries Cells Owner Observed). }
   have[next[Cells[Cursor[Replay Ledger]]]]:=IMCPCExecutionNormalNetRedirectWitness.IMCPCExecutionNormalNetRedirectWitness.actual_step_witness choices inputs initial before after records old Init Domain Run Link Eval Core AfterCore FetchClear Redirect Good(Bank Core).
   exists next. exact(IMCPCExecutionNormalFrontierRedirectStep.IMCPCExecutionNormalFrontierRedirectStep.actual choices inputs initial before after records old next Run Link Eval Core AfterCore Redirect Cells Cursor Replay).
Qed.
End IMCPCExecutionNormalNetStep.
