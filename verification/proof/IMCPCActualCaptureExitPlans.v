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
From NutProof Require IMCPCActualSuccessorLedger.
Module IMCPCActualCaptureExitPlans.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.


























Theorem prediction_plan choices initial whole parent first records ledger:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole parent ledger ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->
 NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.exit_plan choices initial whole parent first(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))
 (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)).
Proof.
 move=>History Run Link Capture.
 refine {|NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_ledger:=ledger;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_history:=History;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_run:=ex_intro _ records Run;
 NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_link:=Link;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_capture:=Capture;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_debts:=Logic.eq_refl|}.
 - exists(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),[::].
   split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole parent first _ _ _ (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_identity choices initial whole parent first _)).
   split;first by rewrite(low_low _(leqnn 39)). split;first reflexivity. by move=>cause.
 - move=>NonBRU.
   exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)),(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
   split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole parent first _ _ _ (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_nonbru_prediction choices initial whole parent first records Run Link Capture NonBRU)).
   split;first reflexivity. split;first reflexivity.
   move=>cause[Same|Empty];last contradiction. subst cause. rewrite/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born NonBRU /=. by left.
Qed.
Theorem wait3_plan choices initial whole parent first records ledger:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole parent ledger ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 3 ->
 NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.exit_plan choices initial whole parent first(low 39(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))
 (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)).
Proof.
 move=>History Run Link Capture State.
 refine {|NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_ledger:=ledger;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_history:=History;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_run:=ex_intro _ records Run;
 NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_link:=Link;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_capture:=Capture;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_debts:=Logic.eq_refl|}.
 - exists(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),(low 39(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait3Handoff(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
   split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole parent first _ _ _ (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_physical choices initial whole parent first _ _ _(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.wait3_birth choices initial whole parent first records Run Link Capture State))).
   split;first by rewrite(low_low _(leqnn 39)). split;first reflexivity.
   move=>cause[Same|Empty];last contradiction. subst cause. rewrite/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born State eqxx. case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)));simpl;tauto.
 - move=>NonBRU.
   exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)),(low 39(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)).
   split.
   + apply NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy. rewrite/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born State eqxx NonBRU. exact(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.wait3_nonbru_route choices initial whole parent first records Run Link Capture State NonBRU).
   + split;first reflexivity. split;first reflexivity. by move=>cause Member.
Qed.
Print Assumptions wait3_plan.
End IMCPCActualCaptureExitPlans.
