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
From NutProof Require IMPCActualSuccessorLedger IMPCWait2ExitPlan IMPCActualWait2Birth IMPCWait2SavedExistence IMWait2CursorStep IMFetchNextInputSpan.
From NutProof Require IMWait3CursorStep IMPCGeneratedWait3Birth IMPCActualLedgerLift IMPCActualCaptureExitPlans.
From NutProof Require IMNormalFinishCursorStep IMOffsetTwoBranchFinishCursorStep.
From NutProof Require IMPCForceConcreteCursorStep IMPCForceExitPlan IMPCForceSequentialPrediction.
From NutProof Require IMPCActualCaptureOutcome IMPCOffsetTwoNoForceCursor IMCFCaptureClassification IMPCStrongNoCaptureStep.
Module IMPCActualCaptureDispatcher.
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
Module CO:=IMPCActualCaptureOutcome.IMPCActualCaptureOutcome.
Theorem no_force choices reset_sample initial whole before after records ledger cache relay q seed pending extra:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Front.domain choices initial whole ->Gen.history choices initial whole before ledger ->
 S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->
 Store.acc 51294%num(Debt.point_store choices before)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(Debt.point_store choices before)=from_nat 3 2 ->
 nth false(Store.acc 46500%num(Debt.point_store choices before))1=false ->
 (extract 2 0(Store.acc 46564%num(Debt.point_store choices before))==from_nat 3 4)=false ->
 CO.outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Link Capture State Offset Branch Force.
 have[c1[r1[q1[p1[After[Realized Prediction]]]]]]:=IMPCOffsetTwoNoForceCursor.IMPCOffsetTwoNoForceCursor.actual_step choices reset_sample initial whole before after records cache relay q seed pending extra Init Domain Run Trace Link Capture State Offset Branch Force.
 have Low:low 39(Store.acc 51298%num(Debt.point_store choices before))=Store.acc 51298%num(Debt.point_store choices before).
 { rewrite -Prediction. exact(IMPCStrongNoCaptureStep.IMPCStrongNoCaptureStep.low_next_cf _). }
 exists c1,r1,q1,p1,(IMPCOffsetTwoNoForceCursor.IMPCOffsetTwoNoForceCursor.claim choices before).
 split;first exact I. split;first exact After. split;first exact Realized. split.
 - rewrite Prediction -{1}Low. constructor. exact(IMPCActualCaptureExitPlans.IMPCActualCaptureExitPlans.prediction_plan choices initial whole before after records ledger History Run Link Capture).
 - split;first (left;by rewrite Prediction(low_low _(leqnn 39))).
   have Born:CO.born choices before ledger=(if E.is_bru(Store.acc 51300%num(Debt.point_store choices before))then[::]else[::J.FinishPrediction(P.cycle choices before)(Debt.point_store choices before)]).
   { rewrite/CO.born/Gen.born/Gen.forceb State Offset Branch Force. destruct extra;cbn;case:(E.is_bru(Store.acc 51300%num(Debt.point_store choices before)));reflexivity. }
   rewrite Born. case NonBRU:(E.is_bru(Store.acc 51300%num(Debt.point_store choices before))).
   { move=>cause Empty. contradiction. }
   move=>cause[Same|Empty];last contradiction. subst cause.
   exists(Debt.plus4(Debt.point_store choices before)).
   exists before,after,(Debt.plus4(Debt.point_store choices before)),(low 39(Store.acc 51298%num(Debt.point_store choices before))),[::J.FinishPrediction(P.cycle choices before)(Debt.point_store choices before)].
   split;first exact(R.legacy choices initial whole before after _ _ _(Gen.route_nonbru_prediction choices initial whole before after records Run Link Capture NonBRU)).
   split;first exact(Debt.safe_here choices initial whole after). split;first by left. split;first reflexivity.
   by rewrite Prediction(low_low _(leqnn 39)).
Qed.
Theorem actual_step choices reset_sample initial whole before after records ledger cache relay q seed pending claim:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Front.domain choices initial whole ->Gen.history choices initial whole before ledger ->
 S.execution choices initial whole before records ->H.history choices initial whole before cache relay q seed pending ->
 J.cursor_realized choices before q pending claim ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 F.capturing(Debt.point_store choices before) ->CO.outcome choices initial whole before after ledger seed.
Proof.
 move=>Init Domain History Run Trace Cursor Link Capture.
 have[Wait2|[Wait3|[extra[State[Zero|[Two|Four]]]]]]:=IMCFCaptureClassification.IMCFCaptureClassification.actual_capture_cases choices initial whole before records Run Domain Capture.
 - exact(CO.wait2 choices reset_sample initial whole before after records ledger cache relay q seed pending claim Init Domain History Run Trace Cursor Link Capture Wait2).
 - exact(CO.wait3 choices reset_sample initial whole before after records ledger cache relay q seed pending Init Domain History Run Trace Link Capture Wait3).
 - exact(CO.normal choices reset_sample initial whole before after records ledger cache relay q seed pending extra false Init Domain History Run Trace Link Capture State Zero).
 - case Branch:(nth false(Store.acc 46500%num(Debt.point_store choices before))1).
   + exact(CO.offset_two_branch choices reset_sample initial whole before after records ledger cache relay q seed pending extra Init Domain History Run Trace Link Capture State Two Branch).
   + case Force:(extract 2 0(Store.acc 46564%num(Debt.point_store choices before))==from_nat 3 4).
     * exact(CO.force choices reset_sample initial whole before after records ledger cache relay q seed pending extra Init Domain History Run Trace Link Capture State Two Branch Force).
     * exact(no_force choices reset_sample initial whole before after records ledger cache relay q seed pending extra Init Domain History Run Trace Link Capture State Two Branch Force).
 - exact(CO.normal choices reset_sample initial whole before after records ledger cache relay q seed pending extra true Init Domain History Run Trace Link Capture State Four).
Qed.
Print Assumptions actual_step.
End IMPCActualCaptureDispatcher.
