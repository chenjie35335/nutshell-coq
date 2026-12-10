From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
From NutProof Require IMPCJointHeadInterface.
From NutProof Require IMPCJointInvariantV2 IMIdleOddAnchorSpan IMRedirectCursorStep IMPCJointSchema IMWait2RequestAnchorSpan IMExtraSixRequestFirstCF IMNoExceptionActualPoint IMIdleWaitingCursor.
From NutProof Require IMPCConcreteCausalLedger.
From NutProof Require IMPCGeneratedCausalLedger IMPCGeneratedRouteSound IMEffectiveSixWait2BirthSound.
From NutProof Require IMPCActualCausalRoutes.
From NutProof Require IMPCActualSuccessorLedger.
From NutProof Require IMPCReceiptCausalProvenance IMPCActualPayloadTransport IMPCExecutionCoupledState.
From NutProof Require IMPCExecutionChainTransport IMPCActualLiveMaterialization IMPCActualNormalLiveStep IMPCActualCaptureDispatcher IMPCExecutionCaptureChain IMPCActualCaptureChain IMPCLogicalRawSources IMPCRealizedCursorCapture IMPCExpectedCursorQuietStep.
From NutProof Require IMPCExecutionQuietWitness IMPCExecutionCaptureWitness IMPCExecutionNetRetireQuietWitness IMPCExecutionNetRetireCaptureWitness.
From NutProof Require FetchResetAliases FetchRedirectCancellation.
From NutProof Require IMPCExecutionNormalTransition.
From NutProof Require IMPCExecutionNetNormalWitness IMPCObservedNormalNetHead IMPCExecutionNormalFrontierStep.
From NutProof Require IMPCExecutionNormalNetCoupledStep IMPCExecutionNormalNetRedirectWitness IMPCExecutionNormalFrontierRedirectStep FetchRedirectLiveWBOwner FetchResetAliases.
Module IMPCExecutionNormalNetStep.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.

Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Module K:=IMPCJointSchema.IMPCJointSchema.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module Path:=IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module Front:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Definition origin(c:J.cell):PH.origin:=Some(J.capture_id c,J.capture_store c).
Theorem actual_step choices inputs initial before after records(old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial (Prefix.samples inputs) before):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs)) true=Some initial ->
 D.domain choices initial (Prefix.samples inputs) ->S.execution choices initial (Prefix.samples inputs) before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial (Prefix.samples inputs) before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->
 is_zero(Store.acc 1297%num(Debt.point_store choices after))=true ->
 is_zero(Store.acc 2%num(Debt.point_store choices before))=true ->
 IMPCObservedNormalNetSuccessorBoundary.IMPCObservedNormalNetSuccessorBoundary.observed_first_successor_raw choices initial(Prefix.samples inputs) ->
 IMPCNormalSuccessorFrontier.IMPCNormalSuccessorFrontier.carries choices initial(Prefix.samples inputs)before old ->
 (is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 exists next:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)after,IMPCNormalSuccessorFrontier.IMPCNormalSuccessorFrontier.carries choices initial(Prefix.samples inputs)after next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top Boundary Carries Bank.
 case NoRedirect:(is_zero(Store.acc 46584%num(Debt.point_store choices before))).
 - have[next[_ NextCarries]]:=IMPCExecutionNormalNetCoupledStep.IMPCExecutionNormalNetCoupledStep.actual_step choices inputs initial before after records old Init Domain Run Link Eval Core AfterCore Top NoRedirect Boundary Carries Bank.
   exists next. exact NextCarries.
 - have Alias:=A.lane_reference_connection(P.actual choices before)46584%num 1324%num 1 ltac:(apply FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.pending;cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.statements List.In];tauto)ltac:(apply FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.field_type;cbn[FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.fields List.In];tauto).
   have Width:size(Store.acc 46584%num(Debt.point_store choices before)) = 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have[bit Shape]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ Width.
   have Redirect:Store.acc 46584%num(Debt.point_store choices before)=[::true].
   { destruct bit;first exact Shape. by rewrite Shape in NoRedirect. }
   have FetchClear:is_zero(Store.acc 46594%num(Debt.point_store choices before))=true.
   { by rewrite(FetchResetAliases.FetchResetAliases.pc_reset_equal(P.actual choices before)). }
   have Good:forall c rest owner,K.cells _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old)=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(K.expected _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old)).
   { move=>c rest owner Cells Owner Observed.
     exact(IMPCObservedNormalNetHead.IMPCObservedNormalNetHead.actual_head choices inputs initial before old c rest owner Init Domain Boundary Carries Cells Owner Observed). }
   have[next[Cells[Cursor[Replay Ledger]]]]:=IMPCExecutionNormalNetRedirectWitness.IMPCExecutionNormalNetRedirectWitness.actual_step_witness choices inputs initial before after records old Init Domain Run Link Eval Core AfterCore FetchClear Redirect Good(Bank Core).
   exists next. exact(IMPCExecutionNormalFrontierRedirectStep.IMPCExecutionNormalFrontierRedirectStep.actual choices inputs initial before after records old next Run Link Eval Core AfterCore Redirect Cells Cursor Replay).
Qed.
Print Assumptions actual_step.
End IMPCExecutionNormalNetStep.
