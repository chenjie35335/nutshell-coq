From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCNoCaptureSpan IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
From NutProof Require IMCPCGeneratedCausalLedger IMCPCGeneratedRouteSound IMCEffectiveSixWait2BirthSound.
From NutProof Require IMCPCActualCausalRoutes IMCPCWait2SavedInverse IMCWait2ActualProducer.
From NutProof Require IBFWaiting2SequentialPrediction IMCPCForceSequentialPrediction IMCWaitingInstructionEncoding.
Module IMCPCActualWait2Birth.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

























Lemma saved_span choices initial whole first current:
 IMCWait2RequestAnchorSpan.IMCWait2RequestAnchorSpan.span choices initial whole first current -> IBFWaitingPCRHold.IBFWaitingPCRHold.span choices initial whole first current.
Proof.
 move=>Span. induction Span as[current|first before after records Span IH Run Link State Clear].
 - exact(IBFWaitingPCRHold.IBFWaitingPCRHold.here choices initial whole current).
 - apply(IBFWaitingPCRHold.IBFWaitingPCRHold.step choices initial whole first before after records IH Run Link). left. exact State.
Qed.
Theorem physical_route choices initial whole parent first records ledger id store:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole parent ledger ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger=Some(id,store) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 2 ->
 NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route choices initial whole parent first(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))))
 [::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper id store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
Proof.
 move=>History Source Run Link Capture Waiting.
 have[producer[waitingfirst[producer_records[Producer[Cycle[Store[Clear[Write[Enter[FirstWaiting Span]]]]]]]]]]:=IMCPCWait2SavedInverse.IMCPCWait2SavedInverse.actual_saved_wait2_origin choices initial whole parent ledger id store History Source Waiting.
 rewrite -Store in Clear Write. rewrite -Cycle -Store.
 have[extra[State[Offset[Ordinary[Input[Mask[Reset Seq]]]]]]]:=IMCWait2ActualProducer.IMCWait2ActualProducer.actual_producer choices initial whole producer waitingfirst producer_records Producer Enter Clear Write FirstWaiting.
 exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.effective_six choices initial whole parent first producer waitingfirst producer_records records extra Producer Enter State Offset Ordinary Input Mask Reset(saved_span choices initial whole waitingfirst parent Span)Run Link Capture Waiting).
Qed.
Theorem born_routes choices initial whole parent first records ledger id store:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole parent ledger ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger=Some(id,store) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 2 ->
 exists expected,NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route choices initial whole parent first expected
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))))
 (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)).
Proof.
 move=>History Source Run Link Capture Waiting.
 have Physical:=physical_route choices initial whole parent first records ledger id store History Source Run Link Capture Waiting.
 have Ordinary:=IMCWaitingInstructionEncoding.IMCWaitingInstructionEncoding.waiting_ordinary choices initial whole parent records Run (or_introl Waiting).
 have Seq:=IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.ordinary_sequential(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)Ordinary.
 rewrite -Seq in Physical.
 rewrite/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born Waiting Source /=.
 case NonBRU:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))).
 - eexists. exact Physical.
 - eexists. exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.compose choices initial whole parent first _ _ _ _ _
 (NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.nonbru_prediction_reverse choices initial whole parent first records Run Link Capture NonBRU)Physical).
Qed.
Theorem pending_complete choices initial whole parent first records ledger id store:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole parent ledger ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger=Some(id,store) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 2 ->
 forall cause,List.In cause(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)) ->
 exists expected,NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole first expected
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))))cause.
Proof.
 move=>History Source Run Link Capture Waiting cause Member.
 have[expected Route]:=born_routes choices initial whole parent first records ledger id store History Source Run Link Capture Waiting.
 exists expected. exists parent,first,expected,(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))),(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)).
 split;first exact Route. split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole first).
 exact(conj Member(conj Logic.eq_refl Logic.eq_refl)).
Qed.
Theorem actual_tail choices initial whole parent first records ledger id store:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole parent ledger ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger=Some(id,store) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 2 ->
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cells_from(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole first)
 (low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))[::]
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))))
 (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)).
Proof.
 move=>History Source Run Domain Link Capture Waiting.
 have Physical:=physical_route choices initial whole parent first records ledger id store History Source Run Link Capture Waiting.
 have[_[_[_[Mask _]]]]:=NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole parent records Run Capture.
 have Prediction:=IBFWaiting2SequentialPrediction.IBFWaiting2SequentialPrediction.actual_sequential(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)Waiting Mask.
 set cause:=NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper id store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent).
 case:(boolP(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))==succB(extract 38 3(Store.acc 46566%num store))))=>/eqP Compat.
 - left. have Equal:=NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.route_sound choices initial whole parent first _ _ _ Domain Physical.
   have Good:low 39(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))=low 39(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))).
   { apply Equal. move=>c[Same|Empty];last contradiction. subst c. exact Compat. }
   rewrite Prediction !(low_low _(leqnn 39)).
   rewrite /NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4 (low_low _(leqnn 39)) in Good. exact Good.
 - right;left. exists cause. split.
   + rewrite/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born Waiting Source /=. case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)));simpl;tauto.
   + split;first exact Compat.
     exists parent,first,(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)),(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))),[::cause].
     split;first exact Physical. split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole first). split;first by left.
     split;last reflexivity. by rewrite Prediction !(low_low _(leqnn 39)).
Qed.
Print Assumptions physical_route.
Print Assumptions born_routes.
End IMCPCActualWait2Birth.
