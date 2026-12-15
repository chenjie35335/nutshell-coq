From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTFrontendPipelineHistory EXMemoryReportExecutionAncestor FetchRedirectLiveWBOwner FetchResetAliases IBFIdleOddNoValid IMCNoExceptionExecutionDomain IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCExecutionNormalFrontierRedirectStep IMCPCExecutionNormalNetCoupledStep IMCPCExecutionNormalNetRedirectWitness IMCPCJointInvariantDraft IMCPCJointSchema IMCPCNormalSuccessorFrontier IMCPCObservedNormalNetHead IMCPCObservedNormalNetSuccessorBoundary LoRunPrefixSamples LoadSynchronizedReceiptExecution MemoryQueueControlEdge ParameterizedRFTransitionCone RFPhaseCorrespondence.

From NutProof Require IMCExceptionNormalRedirect IMCExceptionNormalNoRedirect.
Module IMCExceptionOrdinarySuccessor.
Theorem step choices inputs initial before after records(old:IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 IMCExceptionOrdinaryLink.IMCExceptionOrdinaryLink.ordinary choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->


 IMCExceptionRouting.IMCExceptionRouting.routing choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 (is_zero(Store.acc 1297%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices after))=true ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation (ActualFlatEdgeView.ActualFlatEdgeView.view_state (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) ->
 inhabited (IMCExceptionTrapCoupled.IMCExceptionTrapCoupled.coupled choices initial (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) after).
Proof.
 move=> Init LocalStep Run Link Eval Core AfterCore Startup Boundary NextBank.
 case NoRedirect:(is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))).
 - have Top:is_zero(Store.acc 2%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true.
   { have Reached:=IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached _ _ _ _ _ Run.
     rewrite(IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.reached_input _ _ _ _ _ Startup Reached).
     have Word:=IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.actual_core_word _ _ _ _ _ Startup Run.
     by move:Core;rewrite Word. }
   exact(IMCExceptionNormalNoRedirect.IMCExceptionNormalNoRedirect.actual_step choices inputs initial before after records old
      Init LocalStep Run Link Eval Core AfterCore Top NoRedirect Boundary NextBank).
 - have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)46584%num 1324%num 1 ltac:(apply FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.pending;cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.statements List.In];tauto)ltac:(apply FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.field_type;cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.fields List.In];tauto).
   have Width:size(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)) = 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have[bit Shape]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ Width.
   have Redirect:Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)=[::true].
   { destruct bit;first exact Shape. by rewrite Shape in NoRedirect. }

   exact(IMCExceptionNormalRedirect.IMCExceptionNormalRedirect.redirected_step choices inputs initial before after records old
      Init LocalStep Run Link Eval Core AfterCore Startup Redirect Boundary NextBank).
Qed.
End IMCExceptionOrdinarySuccessor.
