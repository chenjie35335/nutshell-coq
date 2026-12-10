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
From NutProof Require IMPCGeneratedCausalLedger IMPCForceBirthSound IMPCWait2BirthSound IMWait3CursorStep.
Module IMPCGeneratedRouteSound.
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
Theorem physical_sound choices initial whole parent first expected cursor cause:
 Front.domain choices initial whole ->Debt.birth choices initial whole parent first expected cursor cause ->
 J.raw_compatibility cause ->low 39 expected=low 39 cursor.
Proof.
 move=>Domain Born. destruct Born as[parent first records Run Link Capture Shape NonBRU|
 parent first records Run Link Capture Shape|
 producer waitingfirst parent first producer_records records ProducerRun Enter Shape Span Run Link Capture State|
 parent first records Run Link Capture State];move=>Compatible.
 - unfold Debt.plus4. rewrite !(low_low _(leqnn 39)). symmetry. exact Compatible.
 - rewrite(low_low _(leqnn 39)).
   exact(IMPCForceBirthSound.IMPCForceBirthSound.actual_compatible choices initial whole parent records Run Domain Capture Shape Compatible).
 - exact(IMPCWait2BirthSound.IMPCWait2BirthSound.actual_compatible choices initial whole producer waitingfirst parent records Enter Shape Span Run Domain Capture State Compatible).
 - have Equal:=proj2(IMWait3CursorStep.IMWait3CursorStep.prediction_iff choices initial whole parent records Run Domain Capture State)Compatible.
   by rewrite Equal.
Qed.
Theorem route_sound choices initial whole parent first expected cursor causes:
 Front.domain choices initial whole ->Gen.route choices initial whole parent first expected cursor causes ->
 (forall cause,List.In cause causes ->J.raw_compatibility cause) ->low 39 expected=low 39 cursor.
Proof.
 move=>Domain Route. induction Route as[value|expected cursor cause Born|records Run Link Capture NonBRU|expected middle cursor left right Left IHLeft Right IHRight];move=>Compatible.
 - reflexivity.
 - exact(physical_sound choices initial whole parent first expected cursor cause Domain Born(Compatible cause(or_introl Logic.eq_refl))).
 - have Equal:=Compatible _ (or_introl Logic.eq_refl).
   unfold Debt.plus4. rewrite !(low_low _(leqnn 39)). symmetry. exact Equal.
 - have L:low 39 expected=low 39 middle.
   { apply IHLeft. move=>cause Member. apply Compatible. apply List.in_or_app. by left. }
   have R:low 39 middle=low 39 cursor.
   { apply IHRight. move=>cause Member. apply Compatible. apply List.in_or_app. by right. }
   exact(Logic.eq_trans L R).
Qed.
Print Assumptions route_sound.
End IMPCGeneratedRouteSound.
