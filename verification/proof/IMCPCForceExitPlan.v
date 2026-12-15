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
From NutProof Require IMCPCForceSequentialPrediction.
Module IMCPCForceExitPlan.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.


























Lemma born_force k store saved:
 NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_shape store ->NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born k store saved=
 (if NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num store)then[::]else[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction k store])++[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper k store].
Proof.
 move=>[Ordinary[State[Offset[Branch Force]]]]. rewrite/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.forceb Ordinary Offset Branch Force.
 destruct State as[State|State];rewrite State /=;case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num store));reflexivity.
Qed.
Theorem actual_plan choices initial whole parent first records ledger:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.history choices initial whole parent ledger ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_shape(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->
 NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.exit_plan choices initial whole parent first(low 39(IMCExtraSixRequestFirstCF.IMCExtraSixRequestFirstCF.crossing_pc choices parent))
 (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)).
Proof.
 move=>History Run Domain Link Capture Shape.
 have Seq:=IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.ordinary_sequential(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)(proj1 Shape).
 have Prediction:=IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.actual_prediction choices initial whole parent records Run Domain Capture Shape.
 have Physical:=NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole parent first _ _ _(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_physical choices initial whole parent first _ _ _(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_birth choices initial whole parent first records Run Link Capture Shape)).
 have Member:forall cause,List.In cause[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)] ->List.In cause(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)).
 { move=>cause[Same|Empty];last contradiction. subst cause.
   rewrite(born_force _ _ _ Shape). apply List.in_or_app. right. by left. }
 refine {|NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_ledger:=ledger;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_history:=History;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_run:=ex_intro _ records Run;
 NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_link:=Link;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_capture:=Capture;NutProof.IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_debts:=Logic.eq_refl|}.
 - exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)),(low 39(IMCExtraSixRequestFirstCF.IMCExtraSixRequestFirstCF.crossing_pc choices parent)),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
   split;first exact Physical. split;first by rewrite Prediction. exact(conj Logic.eq_refl Member).
 - move=>NonBRU.
   exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)),(low 39(IMCExtraSixRequestFirstCF.IMCExtraSixRequestFirstCF.crossing_pc choices parent)),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
   split;first exact Physical. split;first by rewrite Seq. exact(conj Logic.eq_refl Member).
Qed.
Theorem pending_complete choices initial whole parent first records ledger:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_shape(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->
 forall cause,List.In cause(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.saved_source ledger)) ->
 exists expected,NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole first expected(low 39(IMCExtraSixRequestFirstCF.IMCExtraSixRequestFirstCF.crossing_pc choices parent))cause.
Proof.
 move=>Run Link Capture Shape cause Member.
 have Physical:=NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole parent first _ _ _(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_physical choices initial whole parent first _ _ _(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.force_birth choices initial whole parent first records Run Link Capture Shape)).
 have Seq:=IMCPCForceSequentialPrediction.IMCPCForceSequentialPrediction.ordinary_sequential(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices parent)(proj1 Shape).
 rewrite(born_force _ _ _ Shape)in Member.
 case NonBRU:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))in Member.
 - exists(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)).
   exists parent,first,(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.plus4(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)),(low 39(IMCExtraSixRequestFirstCF.IMCExtraSixRequestFirstCF.crossing_pc choices parent)),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
   exact(conj Physical(conj(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole first)(conj Member(conj Logic.eq_refl Logic.eq_refl)))).
 - exists(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))).
   exists parent,first,(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),(low 39(IMCExtraSixRequestFirstCF.IMCExtraSixRequestFirstCF.crossing_pc choices parent)),[::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent);NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
   split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.compose choices initial whole parent first _ _ _ _ _(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.nonbru_prediction_reverse choices initial whole parent first records Run Link Capture NonBRU)ltac:(rewrite Seq;exact Physical)).
   exact(conj(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole first)(conj Member(conj Logic.eq_refl Logic.eq_refl))).
Qed.
Print Assumptions actual_plan.
Print Assumptions pending_complete.
End IMCPCForceExitPlan.
