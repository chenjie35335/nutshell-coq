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
Module IMPCActualWait2Birth.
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
Theorem physical_route choices initial whole parent first records ledger id store:
 Gen.history choices initial whole parent ledger ->Gen.saved_source ledger=Some(id,store) ->
 S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 2 ->
 R.route choices initial whole parent first(Debt.plus4(Debt.point_store choices parent))
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent))))
 [::J.Wait2Upper id store(P.cycle choices parent)(Debt.point_store choices parent)].
Proof.
 move=>History Source Run Link Capture Waiting.
 have[producer[waitingfirst[producer_records[Producer[Cycle[Store[Clear[Write[Enter[FirstWaiting Span]]]]]]]]]]:=IMPCWait2SavedInverse.IMPCWait2SavedInverse.actual_saved_wait2_origin choices initial whole parent ledger id store History Source Waiting.
 rewrite -Store in Clear Write. rewrite -Cycle -Store.
 have[extra[State[Offset[Ordinary[Input[Mask[Reset Seq]]]]]]]:=IMWait2ActualProducer.IMWait2ActualProducer.actual_producer choices initial whole producer waitingfirst producer_records Producer Enter Clear Write FirstWaiting.
 exact(R.effective_six choices initial whole parent first producer waitingfirst producer_records records extra Producer Enter State Offset Ordinary Input Mask Reset(IMWait2SequentialResumeCause.IMWait2SequentialResumeCause.saved_span choices initial whole waitingfirst parent Span)Run Link Capture Waiting).
Qed.
Theorem born_routes choices initial whole parent first records ledger id store:
 Gen.history choices initial whole parent ledger ->Gen.saved_source ledger=Some(id,store) ->
 S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 2 ->
 exists expected,R.route choices initial whole parent first expected
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent))))
 (Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)).
Proof.
 move=>History Source Run Link Capture Waiting.
 have Physical:=physical_route choices initial whole parent first records ledger id store History Source Run Link Capture Waiting.
 rewrite/Gen.born Waiting Source /=.
 case NonBRU:(E.is_bru(Store.acc 51300%num(Debt.point_store choices parent))).
 - eexists. exact Physical.
 - eexists. exact(R.compose choices initial whole parent first _ _ _ _ _
 (R.nonbru_prediction_reverse choices initial whole parent first records Run Link Capture NonBRU)Physical).
Qed.
Theorem pending_complete choices initial whole parent first records ledger id store:
 Gen.history choices initial whole parent ledger ->Gen.saved_source ledger=Some(id,store) ->
 S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 2 ->
 forall cause,List.In cause(Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)) ->
 exists expected,R.pending choices initial whole first expected
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent))))cause.
Proof.
 move=>History Source Run Link Capture Waiting cause Member.
 have[expected Route]:=born_routes choices initial whole parent first records ledger id store History Source Run Link Capture Waiting.
 exists expected. exists parent,first,expected,(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent)))),(Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)).
 split;first exact Route. split;first exact(Debt.safe_here choices initial whole first).
 exact(conj Member(conj Logic.eq_refl Logic.eq_refl)).
Qed.
Theorem actual_tail choices initial whole parent first records ledger id store:
 Gen.history choices initial whole parent ledger ->Gen.saved_source ledger=Some(id,store) ->
 S.execution choices initial whole parent records ->Front.domain choices initial whole ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 2 ->
 K.cells_from(R.instance choices initial whole first)
 (low 39(Store.acc 51298%num(Debt.point_store choices parent)))[::]
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent))))
 (Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)).
Proof.
 move=>History Source Run Domain Link Capture Waiting.
 have Physical:=physical_route choices initial whole parent first records ledger id store History Source Run Link Capture Waiting.
 have[_[_[_[_[Mask _]]]]]:=F.actual_capture choices initial whole parent records Run Domain Capture.
 have Prediction:=IBFWaiting2SequentialPrediction.IBFWaiting2SequentialPrediction.actual_sequential(P.actual choices parent)Waiting Mask.
 set cause:=J.Wait2Upper id store(P.cycle choices parent)(Debt.point_store choices parent).
 case:(boolP(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent))==succB(extract 38 3(Store.acc 46566%num store))))=>/eqP Compat.
 - left. have Equal:=R.route_sound choices initial whole parent first _ _ _ Domain Physical.
   have Good:low 39(Debt.plus4(Debt.point_store choices parent))=low 39(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent)))).
   { apply Equal. move=>c[Same|Empty];last contradiction. subst c. exact Compat. }
   rewrite Prediction !(low_low _(leqnn 39)).
   rewrite /Debt.plus4 (low_low _(leqnn 39)) in Good. exact Good.
 - right;left. exists cause. split.
   + rewrite/Gen.born Waiting Source /=. case:(E.is_bru(Store.acc 51300%num(Debt.point_store choices parent)));simpl;tauto.
   + split;first exact Compat.
     exists parent,first,(Debt.plus4(Debt.point_store choices parent)),(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(Debt.point_store choices parent)))),[::cause].
     split;first exact Physical. split;first exact(Debt.safe_here choices initial whole first). split;first by left.
     split;last reflexivity. by rewrite Prediction !(low_low _(leqnn 39)).
Qed.
Print Assumptions physical_route.
Print Assumptions born_routes.
End IMPCActualWait2Birth.
