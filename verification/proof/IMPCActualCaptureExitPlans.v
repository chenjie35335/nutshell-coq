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
Module IMPCActualCaptureExitPlans.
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
Theorem prediction_plan choices initial whole parent first records ledger:
 Gen.history choices initial whole parent ledger ->S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->
 SL.exit_plan choices initial whole parent first(low 39(Store.acc 51298%num(Debt.point_store choices parent)))
 (Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)).
Proof.
 move=>History Run Link Capture.
 refine {|SL.source_ledger:=ledger;SL.source_history:=History;SL.source_run:=ex_intro _ records Run;
 SL.source_link:=Link;SL.source_capture:=Capture;SL.source_debts:=Logic.eq_refl|}.
 - exists(low 39(Store.acc 51298%num(Debt.point_store choices parent))),(low 39(Store.acc 51298%num(Debt.point_store choices parent))),[::].
   split;first exact(R.legacy choices initial whole parent first _ _ _ (Gen.route_identity choices initial whole parent first _)).
   split;first by rewrite(low_low _(leqnn 39)). split;first reflexivity. by move=>cause.
 - move=>NonBRU.
   exists(Debt.plus4(Debt.point_store choices parent)),(low 39(Store.acc 51298%num(Debt.point_store choices parent))),[::J.FinishPrediction(P.cycle choices parent)(Debt.point_store choices parent)].
   split;first exact(R.legacy choices initial whole parent first _ _ _ (Gen.route_nonbru_prediction choices initial whole parent first records Run Link Capture NonBRU)).
   split;first reflexivity. split;first reflexivity.
   move=>cause[Same|Empty];last contradiction. subst cause. rewrite/Gen.born NonBRU /=. by left.
Qed.
Theorem wait3_plan choices initial whole parent first records ledger:
 Gen.history choices initial whole parent ledger ->S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 3 ->
 SL.exit_plan choices initial whole parent first(low 39(Store.acc 46564%num(Debt.point_store choices parent)))
 (Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)).
Proof.
 move=>History Run Link Capture State.
 refine {|SL.source_ledger:=ledger;SL.source_history:=History;SL.source_run:=ex_intro _ records Run;
 SL.source_link:=Link;SL.source_capture:=Capture;SL.source_debts:=Logic.eq_refl|}.
 - exists(low 39(Store.acc 51298%num(Debt.point_store choices parent))),(low 39(Store.acc 46564%num(Debt.point_store choices parent))),[::J.Wait3Handoff(P.cycle choices parent)(Debt.point_store choices parent)(P.cycle choices parent)(Debt.point_store choices parent)].
   split;first exact(R.legacy choices initial whole parent first _ _ _ (Gen.route_physical choices initial whole parent first _ _ _(Debt.wait3_birth choices initial whole parent first records Run Link Capture State))).
   split;first by rewrite(low_low _(leqnn 39)). split;first reflexivity.
   move=>cause[Same|Empty];last contradiction. subst cause. rewrite/Gen.born State eqxx. case:(E.is_bru(Store.acc 51300%num(Debt.point_store choices parent)));simpl;tauto.
 - move=>NonBRU.
   exists(Debt.plus4(Debt.point_store choices parent)),(low 39(Store.acc 46564%num(Debt.point_store choices parent))),(Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)).
   split.
   + apply R.legacy. rewrite/Gen.born State eqxx NonBRU. exact(Gen.wait3_nonbru_route choices initial whole parent first records Run Link Capture State NonBRU).
   + split;first reflexivity. split;first reflexivity. by move=>cause Member.
Qed.
Print Assumptions wait3_plan.
End IMPCActualCaptureExitPlans.
