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
From NutProof Require IMCPCActualCausalRoutes.
From NutProof Require IBFWaiting2SequentialPrediction IMCWaitingInstructionEncoding IMCPCForceSequentialPrediction.
From NutProof Require IMCPCActualWait2Birth IMCPCWait2SavedExistence IMCPCActualSuccessorLedger.
Module IMCPCWait2ExitPlan.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.



























Theorem actual_plan choices initial whole parent first records ledger:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole parent ledger ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 2 ->
 inhabited(NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.exit_plan choices initial whole parent first
 (cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))))
 (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger))).
Proof.
 move=>History Run Domain Link Capture Waiting.
 have Ordinary:=IMCWaitingInstructionEncoding.IMCWaitingInstructionEncoding.waiting_ordinary choices initial whole parent records Run (or_introl Waiting).
 have Seq:=IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.ordinary_sequential(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)Ordinary.
 have[id[store Source]]:=IMCPCWait2SavedExistence.IMCPCWait2SavedExistence.actual_saved_exists choices initial whole parent ledger History Waiting.
 have Physical:=NutProof.IMCPCActualWait2Birth.IMCPCActualWait2Birth.physical_route choices initial whole parent first records ledger id store History Source Run Link Capture Waiting.
 have[_[_[_[Mask _]]]]:=NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.actual_capture choices initial whole parent records Run Capture.
 have Prediction:=IBFWaiting2SequentialPrediction.IBFWaiting2SequentialPrediction.actual_sequential(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)Waiting Mask.
 have Member:forall cause,List.In cause[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper id store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)] ->List.In cause(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)).
 { move=>cause[Same|Empty];last contradiction. subst cause.
   rewrite/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born Waiting Source /=. case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)));simpl;tauto. }
 constructor. refine {|NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_ledger:=ledger;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_history:=History;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_run:=ex_intro _ records Run;
 NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_link:=Link;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_capture:=Capture;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_debts:=Logic.eq_refl|}.
 - exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)),(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper id store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
   split;first exact Physical. split;first by rewrite Prediction. exact(conj Logic.eq_refl Member).
 - move=>NonBRU.
   exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)),(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper id store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
   split;first exact Physical. split;first by rewrite Seq. exact(conj Logic.eq_refl Member).
Qed.
Print Assumptions actual_plan.
End IMCPCWait2ExitPlan.
