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
Module IMPCExecutionNetNormalWitness.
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
 is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 (forall c rest owner,K.cells _ _ _ _ _ (IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old)=c::rest ->J.cell_owner c=Some owner ->J.wb_observed choices initial(Prefix.samples inputs)before owner ->J.cell_pc c=low 39(K.expected _ _ _ _ _ (IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old))) ->
 (is_zero(Store.acc 1297%num(Debt.point_store choices before))=true ->RF.state_relation(V.view_state(P.actual choices before))) ->
 exists next:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(Prefix.samples inputs)after,IMPCExecutionNormalTransition.IMPCExecutionNormalTransition.step choices initial(Prefix.samples inputs)before after old next.
Proof.
 move=>Init Domain Run Link Eval Core AfterCore Top NoRedirect Good Bank.
 have Reset:is_zero(Store.acc 1343%num(Debt.point_store choices before))=true.
 { rewrite(FetchResetAliases.FetchResetAliases.shared_reset(P.actual choices before)). exact Core. }
 have Flush:is_zero(Store.acc 47254%num(Debt.point_store choices before))=true.
 { have[_[FrontFlush _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(P.actual choices before).
   by rewrite FrontFlush NoRedirect. }
 case NoCapture:(is_zero(Store.acc 47215%num(Debt.point_store choices before))).
 - case Retire:(E.retire_owner choices before)=>[owner|].
   + exact(IMPCExecutionNetRetireQuietWitness.IMPCExecutionNetRetireQuietWitness.actual_step choices inputs initial before after records old owner Init Domain Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire Good Bank).
   + exact(IMPCExecutionQuietWitness.IMPCExecutionQuietWitness.actual_step choices (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs)) initial (Prefix.samples inputs) before after records old Init (D.im_domain _ _ _ Domain) Run Link Eval Core AfterCore Top NoRedirect Reset Flush NoCapture Retire).
 - have Capture:F.capturing(Debt.point_store choices before)by split;[exact Reset|split;[exact Flush|exact NoCapture]].
   case Retire:(E.retire_owner choices before)=>[owner|].
   + exact(IMPCExecutionNetRetireCaptureWitness.IMPCExecutionNetRetireCaptureWitness.actual_step choices inputs initial before after records old owner Init Domain Run Link Eval Core AfterCore Top NoRedirect Capture Retire Good Bank).
   + exact(IMPCExecutionCaptureWitness.IMPCExecutionCaptureWitness.actual_step choices (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(Prefix.samples inputs)) initial (Prefix.samples inputs) before after records old Init (D.im_domain _ _ _ Domain) Run Link Eval Core AfterCore Top NoRedirect Capture Retire).
Qed.
Print Assumptions actual_step.
End IMPCExecutionNetNormalWitness.
