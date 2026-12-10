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
From NutProof Require IMPCActualCausalRoutes IMPCWait2SavedInverse IMWait2ActualProducer IMWait2SequentialResumeCause.
From NutProof Require IBFWaiting2SequentialPrediction.
From NutProof Require IMPCActualWait2Birth IMPCWait2SavedExistence IMPCActualSuccessorLedger.
Module IMPCWait2ExitPlan.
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
Module B:=IMPCActualWait2Birth.IMPCActualWait2Birth.
Theorem actual_plan choices initial whole parent first records ledger:
 Gen.history choices initial whole parent ledger ->S.execution choices initial whole parent records ->
 Front.domain choices initial whole ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 2 ->
 inhabited(SL.exit_plan choices initial whole parent first
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent))))
 (Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger))).
Proof.
 move=>History Run Domain Link Capture Waiting.
 have[id[store Source]]:=IMPCWait2SavedExistence.IMPCWait2SavedExistence.actual_saved_exists choices initial whole parent ledger History Waiting.
 have Physical:=B.physical_route choices initial whole parent first records ledger id store History Source Run Link Capture Waiting.
 have[_[_[_[_[Mask _]]]]]:=F.actual_capture choices initial whole parent records Run Domain Capture.
 have Prediction:=IBFWaiting2SequentialPrediction.IBFWaiting2SequentialPrediction.actual_sequential(P.actual choices parent)Waiting Mask.
 have Member:forall cause,List.In cause[::J.Wait2Upper id store(P.cycle choices parent)(Debt.point_store choices parent)] ->List.In cause(Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)).
 { move=>cause[Same|Empty];last contradiction. subst cause.
   rewrite/Gen.born Waiting Source /=. case:(E.is_bru(Store.acc 51300%num(Debt.point_store choices parent)));simpl;tauto. }
 constructor. refine {|SL.source_ledger:=ledger;SL.source_history:=History;SL.source_run:=ex_intro _ records Run;
 SL.source_link:=Link;SL.source_capture:=Capture;SL.source_debts:=Logic.eq_refl|}.
 - exists(Debt.plus4(Debt.point_store choices parent)),(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent)))),[::J.Wait2Upper id store(P.cycle choices parent)(Debt.point_store choices parent)].
   split;first exact Physical. split;first by rewrite Prediction. exact(conj Logic.eq_refl Member).
 - move=>NonBRU.
   exists(Debt.plus4(Debt.point_store choices parent)),(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent)))),[::J.Wait2Upper id store(P.cycle choices parent)(Debt.point_store choices parent)].
   exact(conj Physical(conj Logic.eq_refl(conj Logic.eq_refl Member))).
Qed.
Print Assumptions actual_plan.
End IMPCWait2ExitPlan.
