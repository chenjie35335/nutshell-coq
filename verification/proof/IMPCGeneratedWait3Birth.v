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
From NutProof Require IMPCGeneratedCausalLedger IMWait3CursorStep.
Module IMPCGeneratedWait3Birth.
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
Theorem born_routes choices initial whole parent first records saved:
 S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 3 ->
 exists expected,Gen.route choices initial whole parent first expected
 (low 39(Store.acc 46564%num(Debt.point_store choices parent)))
 (Gen.born(P.cycle choices parent)(Debt.point_store choices parent)saved).
Proof.
 move=>Run Link Capture State.
 rewrite/Gen.born State eqxx.
 case NonBRU:(E.is_bru(Store.acc 51300%num(Debt.point_store choices parent))).
 - eexists. exact(Gen.route_physical choices initial whole parent first _ _ _(Debt.wait3_birth choices initial whole parent first records Run Link Capture State)).
 - eexists. exact(Gen.wait3_nonbru_route choices initial whole parent first records Run Link Capture State NonBRU).
Qed.
Theorem pending_complete choices initial whole parent first records saved:
 S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 3 ->
 forall cause,List.In cause(Gen.born(P.cycle choices parent)(Debt.point_store choices parent)saved) ->
 exists expected,Gen.pending choices initial whole first expected
 (low 39(Store.acc 46564%num(Debt.point_store choices parent)))cause.
Proof.
 move=>Run Link Capture State cause Member.
 have[expected Route]:=born_routes choices initial whole parent first records saved Run Link Capture State.
 exists expected. exists parent,first,expected,(low 39(Store.acc 46564%num(Debt.point_store choices parent))),
 (Gen.born(P.cycle choices parent)(Debt.point_store choices parent)saved).
 split;first exact Route. split;first exact(Debt.safe_here choices initial whole first).
 exact(conj Member(conj Logic.eq_refl Logic.eq_refl)).
Qed.
Theorem actual_tail choices initial whole parent first records saved:
 S.execution choices initial whole parent records ->Front.domain choices initial whole ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 3 ->
 K.cells_from(Gen.instance choices initial whole first)
 (low 39(Store.acc 51298%num(Debt.point_store choices parent)))[::]
 (low 39(Store.acc 46564%num(Debt.point_store choices parent)))
 (Gen.born(P.cycle choices parent)(Debt.point_store choices parent)saved).
Proof.
 move=>Run Domain Link Capture State.
 case: (boolP(low 39(Store.acc 51286%num(Debt.point_store choices parent))==low 39(Store.acc 46564%num(Debt.point_store choices parent))))=>/eqP Compatible.
 - left. have Equal:=proj2(IMWait3CursorStep.IMWait3CursorStep.prediction_iff choices initial whole parent records Run Domain Capture State)Compatible.
   by rewrite Equal.
 - right;left. exists(J.Wait3Handoff(P.cycle choices parent)(Debt.point_store choices parent)(P.cycle choices parent)(Debt.point_store choices parent)). split.
   + rewrite/Gen.born State eqxx. case:(E.is_bru(Store.acc 51300%num(Debt.point_store choices parent)));simpl;tauto.
   + split;first exact Compatible.
     exists parent,first,(low 39(Store.acc 51298%num(Debt.point_store choices parent))),
       (low 39(Store.acc 46564%num(Debt.point_store choices parent))),
       [::J.Wait3Handoff(P.cycle choices parent)(Debt.point_store choices parent)(P.cycle choices parent)(Debt.point_store choices parent)].
     split;first exact(Gen.route_physical choices initial whole parent first _ _ _(Debt.wait3_birth choices initial whole parent first records Run Link Capture State)).
     split;first exact(Debt.safe_here choices initial whole first). split;first by left. split;reflexivity.
Qed.
Print Assumptions pending_complete.
Print Assumptions actual_tail.
End IMPCGeneratedWait3Birth.
