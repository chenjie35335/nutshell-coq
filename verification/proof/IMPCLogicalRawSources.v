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
From NutProof Require IMPCActualPayloadTransport IMPCCompleteLiveSources IMPCMaterializedLiveOrder.
From NutProof Require FrontendLiveOriginConservation.
From NutProof Require IMPCActualNormalLiveStep.
Module IMPCLogicalRawSources.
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
Module R:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module SL:=IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.
Module NL:=IMPCActualNormalLiveStep.IMPCActualNormalLiveStep.
Theorem pending_sources choices initial whole current expected cursor cause:
 R.pending choices initial whole current expected cursor cause ->
 J.raw_sources choices initial whole cause.
Proof.
 move=>[parent[first[e[a[causes[Route[Quiet[Member Rest]]]]]]]].
 exact(R.route_sources choices initial whole parent first e a causes Route cause Member).
Qed.
Theorem actual_logical_sources choices initial whole before owners cells debts:
 (forall c,List.In c cells ->J.source_binding choices initial whole before owners c) ->
 (forall cause,List.In cause debts ->exists expected cursor,
   R.pending choices initial whole before expected cursor cause) ->
 forall c,List.In c(NL.logical choices before cells debts) ->
 forall cause,List.In cause(J.cell_causes c) ->J.raw_sources choices initial whole cause.
Proof.
 move=>Bindings Pending c Member cause InCause.
 rewrite/NL.logical in Member.
 apply List.in_app_or in Member as[Old|Fresh].
 - have InOld:=NL.drop_member _ (NL.retired_count choices before)cells c Old.
   have[_[_[_[_ Sources]]]]:=Bindings c InOld.
   exact(Sources cause InCause).
 - case Valid:(is_zero(Store.acc 47215%num(Debt.point_store choices before)))in Fresh;first contradiction.
   destruct Fresh as[Same|Empty];last contradiction. subst c.
   change(List.In cause debts)in InCause.
   have[expected[cursor Actual]]:=Pending cause InCause.
   exact(pending_sources choices initial whole before expected cursor cause Actual).
Qed.
Print Assumptions pending_sources.
Print Assumptions actual_logical_sources.
End IMPCLogicalRawSources.
