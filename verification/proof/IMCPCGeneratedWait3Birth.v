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
From NutProof Require IMCPCGeneratedCausalLedger IMCPCForceBirthSound IMCPCWait2BirthSound IMCWait3CursorStep.
From NutProof Require IMCPCGeneratedCausalLedger IMCWait3CursorStep IMCPCWait3PredictionCompatibility.
Module IMCPCGeneratedWait3Birth.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
























Theorem born_routes choices initial whole parent first records saved:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 3 ->
 exists expected,NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route choices initial whole parent first expected
 (low 39(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))
 (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)saved).
Proof.
 move=>Run Link Capture State.
 rewrite/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born State eqxx.
 case NonBRU:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))).
 - eexists. exact(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_physical choices initial whole parent first _ _ _(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.wait3_birth choices initial whole parent first records Run Link Capture State)).
 - eexists. exact(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.wait3_nonbru_route choices initial whole parent first records Run Link Capture State NonBRU).
Qed.
Theorem pending_complete choices initial whole parent first records saved:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 3 ->
 forall cause,List.In cause(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)saved) ->
 exists expected,NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending choices initial whole first expected
 (low 39(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))cause.
Proof.
 move=>Run Link Capture State cause Member.
 have[expected Route]:=born_routes choices initial whole parent first records saved Run Link Capture State.
 exists expected. exists parent,first,expected,(low 39(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),
 (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)saved).
 split;first exact Route. split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole first).
 exact(conj Member(conj Logic.eq_refl Logic.eq_refl)).
Qed.
Theorem actual_tail choices initial whole parent first records saved:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->NutProof.FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 NutProof.IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->Store.acc 51294%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 3 ->
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cells_from(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.instance choices initial whole first)
 (low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))[::]
 (low 39(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))
 (NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)saved).
Proof.
 move=>Run Domain Link Capture State.
 case: (boolP(low 39(Store.acc 51286%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))==low 39(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))))=>/eqP Compatible.
 - left. have Equal:=proj2(IMCPCWait3PredictionCompatibility.IMCPCWait3PredictionCompatibility.prediction_iff choices initial whole parent records Run Capture State)Compatible.
   by rewrite Equal.
 - right;left. exists(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait3Handoff(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)). split.
   + rewrite/NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.born State eqxx. case:(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)));simpl;tauto.
   + split;first exact Compatible.
     exists parent,first,(low 39(Store.acc 51298%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),
       (low 39(Store.acc 46564%num(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))),
       [::NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait3Handoff(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
     split;first exact(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.route_physical choices initial whole parent first _ _ _(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.wait3_birth choices initial whole parent first records Run Link Capture State)).
     split;first exact(NutProof.IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here choices initial whole first). split;first by left. split;reflexivity.
Qed.
Print Assumptions pending_complete.
Print Assumptions actual_tail.
End IMCPCGeneratedWait3Birth.
