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
From NutProof Require IMPCForceSequentialPrediction.
Module IMPCForceExitPlan.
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
Lemma born_force k store saved:
 Debt.force_shape store ->Gen.born k store saved=
 (if E.is_bru(Store.acc 51300%num store)then[::]else[::J.FinishPrediction k store])++[::J.ForceUpper k store].
Proof.
 move=>[State[Offset[Branch Force]]]. rewrite/Gen.born/Gen.forceb Offset Branch Force.
 destruct State as[State|State];rewrite State /=;case:(E.is_bru(Store.acc 51300%num store));reflexivity.
Qed.
Theorem actual_plan choices initial whole parent first records ledger:
 Gen.history choices initial whole parent ledger ->S.execution choices initial whole parent records ->
 Front.domain choices initial whole ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Debt.force_shape(Debt.point_store choices parent) ->
 SL.exit_plan choices initial whole parent first(low 39(IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.crossing_pc choices parent))
 (Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)).
Proof.
 move=>History Run Domain Link Capture Shape.
 have Prediction:=IMPCForceSequentialPrediction.IMPCForceSequentialPrediction.actual_prediction choices initial whole parent records Run Domain Capture Shape.
 have Physical:=R.legacy choices initial whole parent first _ _ _(Gen.route_physical choices initial whole parent first _ _ _(Debt.force_birth choices initial whole parent first records Run Link Capture Shape)).
 have Member:forall cause,List.In cause[::J.ForceUpper(P.cycle choices parent)(Debt.point_store choices parent)] ->List.In cause(Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)).
 { move=>cause[Same|Empty];last contradiction. subst cause.
   rewrite(born_force _ _ _ Shape). apply List.in_or_app. right. by left. }
 refine {|SL.source_ledger:=ledger;SL.source_history:=History;SL.source_run:=ex_intro _ records Run;
 SL.source_link:=Link;SL.source_capture:=Capture;SL.source_debts:=Logic.eq_refl|}.
 - exists(Debt.plus4(Debt.point_store choices parent)),(low 39(IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.crossing_pc choices parent)),[::J.ForceUpper(P.cycle choices parent)(Debt.point_store choices parent)].
   split;first exact Physical. split;first by rewrite Prediction. exact(conj Logic.eq_refl Member).
 - move=>NonBRU.
   exists(Debt.plus4(Debt.point_store choices parent)),(low 39(IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.crossing_pc choices parent)),[::J.ForceUpper(P.cycle choices parent)(Debt.point_store choices parent)].
   exact(conj Physical(conj Logic.eq_refl(conj Logic.eq_refl Member))).
Qed.
Theorem pending_complete choices initial whole parent first records ledger:
 S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Debt.force_shape(Debt.point_store choices parent) ->
 forall cause,List.In cause(Gen.born(P.cycle choices parent)(Debt.point_store choices parent)(Gen.saved_source ledger)) ->
 exists expected,R.pending choices initial whole first expected(low 39(IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.crossing_pc choices parent))cause.
Proof.
 move=>Run Link Capture Shape cause Member.
 have Physical:=R.legacy choices initial whole parent first _ _ _(Gen.route_physical choices initial whole parent first _ _ _(Debt.force_birth choices initial whole parent first records Run Link Capture Shape)).
 rewrite(born_force _ _ _ Shape)in Member.
 case NonBRU:(E.is_bru(Store.acc 51300%num(Debt.point_store choices parent)))in Member.
 - exists(Debt.plus4(Debt.point_store choices parent)).
   exists parent,first,(Debt.plus4(Debt.point_store choices parent)),(low 39(IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.crossing_pc choices parent)),[::J.ForceUpper(P.cycle choices parent)(Debt.point_store choices parent)].
   exact(conj Physical(conj(Debt.safe_here choices initial whole first)(conj Member(conj Logic.eq_refl Logic.eq_refl)))).
 - exists(low 39(Store.acc 51298%num(Debt.point_store choices parent))).
   exists parent,first,(low 39(Store.acc 51298%num(Debt.point_store choices parent))),(low 39(IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.crossing_pc choices parent)),[::J.FinishPrediction(P.cycle choices parent)(Debt.point_store choices parent);J.ForceUpper(P.cycle choices parent)(Debt.point_store choices parent)].
   split;first exact(R.compose choices initial whole parent first _ _ _ _ _(R.nonbru_prediction_reverse choices initial whole parent first records Run Link Capture NonBRU)Physical).
   exact(conj(Debt.safe_here choices initial whole first)(conj Member(conj Logic.eq_refl Logic.eq_refl))).
Qed.
Print Assumptions actual_plan.
Print Assumptions pending_complete.
End IMPCForceExitPlan.
